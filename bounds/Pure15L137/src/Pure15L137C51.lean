import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2081 : Forces 15 137 10 [1,3,0,0,0,0,0,7,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a325a5055344f34518828c2),(2,p 0x75d2d6a2e52504d13cd24418820c2),(2,p 0x1d2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2082 : Forces 15 137 10 [1,3,9,0,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(186,p 0x3ae9cb5192d282aaa278c41862083102),(651,p 0x3ae9cb5172d282a9a268a41852082902),(47,p 0x3ac96b51529282289a58841842082102),(186,p 0x3ac96b51529282279a58841842082102),(46,p 0x3ab96b51529282279a58841842082102),(326,p 0x3ab96b51525282279a2108),(232,p 0xc63079a294a)] ?_
  decide +kernel

theorem step2083 : Forces 15 137 10 [1,3,0,9,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9998 [(556,p 0x3ae9cb5192d282aaa2394834518828c2),(277,p 0x3ae9cb5192d282a9a2394834518828c2),(278,p 0x3ac96b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step4239 : Forces 15 137 11 [1,3,0,0,9,0,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4240 : Forces 15 137 11 [1,3,10,0,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(278,p 0x1d74e5a8b96941554831478c41862083102),(555,p 0x1d74e5a8b96941544831468a41852082902),(278,p 0x7572d6a2a525044f18c5162106),(556,p 0x1d5cb5a8a9294113c63142108)] ?_
  decide +kernel

theorem step4241 : Forces 15 137 11 [1,3,0,10,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step9328 : Forces 15 137 12 [1,3,0,0,9,10,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9329 : Forces 15 137 12 [1,3,11,0,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step9330 : Forces 15 137 12 [1,3,0,11,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step9331 : Forces 15 137 12 [1,3,0,0,9,10,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xeba72d464b4a0524e292612929134618830c2),(702,p 0x75d396a2e5a50292712930f2c518828c2),(527,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step9332 : Forces 15 137 12 [1,3,0,0,9,10,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xeba72d4396918b41728e614729134618830c2),(1,p 0xeba72d4316916b41524e610728f34518828c2),(1,p 0x1d5cb5a888e730b24318818c2)] ?_
  decide +kernel

theorem step9333 : Forces 15 137 12 [1,3,0,0,9,10,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96941524e610728f34518828c2),(434,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9334 : Forces 15 137 12 [1,3,0,0,9,10,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step4242 : Forces 15 137 11 [1,3,0,0,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9329⟩, step9330⟩, True.intro⟩, True.intro⟩, step9331⟩, True.intro⟩, step9332⟩, True.intro⟩, step9333⟩, step9334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4243 : Forces 15 137 11 [1,3,0,0,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0x1d74e5a8c96940a49ca90628f34518828c2),(294,p 0x1d74e5a8b96940a49c990628f2c518828c2),(294,p 0x1d74e5a8b94940a49c990628d2c518828c2),(589,p 0xeae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step4244 : Forces 15 137 11 [1,3,0,0,9,0,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4245 : Forces 15 137 11 [1,3,0,0,9,0,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9335 : Forces 15 137 12 [1,3,0,0,9,0,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9336 : Forces 15 137 12 [1,3,11,0,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a8b94941544831468a41852082902),(834,p 0x5cb5a8a9294113c63142908),(833,p 0x2d6b14948f3463142108)] ?_
  decide +kernel

theorem step9337 : Forces 15 137 12 [1,3,0,11,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18187 : Forces 15 137 13 [1,3,0,0,9,11,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18188 : Forces 15 137 13 [1,3,12,0,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step18189 : Forces 15 137 13 [1,3,0,12,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28849 : Forces 15 137 14 [1,3,0,0,9,11,12,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28850 : Forces 15 137 14 [1,3,13,0,9,11,12,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28851 : Forces 15 137 14 [1,3,0,13,9,11,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28852 : Forces 15 137 14 [1,3,0,0,9,11,12,7,13,5,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step28853 : Forces 15 137 14 [1,3,0,0,9,11,12,7,0,5,13,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step18190 : Forces 15 137 13 [1,3,0,0,9,11,12,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step28849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28850⟩, step28851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28852⟩, True.intro⟩, step28853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18191 : Forces 15 137 13 [1,3,0,0,9,11,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10007 [(556,p 0x3a72d439691cb41528e612729134618830c2),(555,p 0xb5ac88e730b1c318818c2),(556,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step18192 : Forces 15 137 13 [1,3,0,0,9,11,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9338 : Forces 15 137 12 [1,3,0,0,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step18187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18188⟩, step18189⟩, True.intro⟩, True.intro⟩, step18190⟩, True.intro⟩, step18191⟩, True.intro⟩, step18192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9339 : Forces 15 137 12 [1,3,0,0,9,0,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step9340 : Forces 15 137 12 [1,3,0,0,9,0,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step9341 : Forces 15 137 12 [1,3,0,0,9,0,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 9 11 11 13 16 ?_
  decide +kernel

theorem step4246 : Forces 15 137 11 [1,3,0,0,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step9335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9336⟩, step9337⟩, True.intro⟩, step9338⟩, step9339⟩, True.intro⟩, step9340⟩, True.intro⟩, step9341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2084 : Forces 15 137 10 [1,3,0,0,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4240⟩, step4241⟩, True.intro⟩, step4242⟩, step4243⟩, True.intro⟩, step4244⟩, True.intro⟩, step4245⟩, step4246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4247 : Forces 15 137 11 [1,3,0,0,0,9,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4248 : Forces 15 137 11 [1,3,10,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x1d74e5a8b96941524e62268c41852082902),(270,p 0x1d64b5a8a94941120e61a58841842082102),(541,p 0x1d5cb5a8a9294111ce61a2108)] ?_
  decide +kernel

theorem step4249 : Forces 15 137 11 [1,3,0,10,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 164 [(1,p 0x1d74e5a8d98941528e622414834618830c2),(1,p 0x1d74e5a8c96941528e622414834618830c2),(8,p 0x1d74e5a8c96941528e622394834518828c2),(4,p 0x1d74e5a8b96941524e62231482c518828c2),(4,p 0x1d64b5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step9342 : Forces 15 137 12 [1,3,0,0,10,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9343 : Forces 15 137 12 [1,3,11,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xeba72d45cb4a0a92730839468c41862083102),(416,p 0xeba72d45cb4a0a92730839468c41852082902),(834,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step9344 : Forces 15 137 12 [1,3,0,11,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10005 [(149,p 0xeba72d46cc4a0b94730a39449c83c618830c2),(299,p 0xeba72d464b4a0a92730839439c834618830c2),(149,p 0xeba72d464b4a0a92730839439c834518828c2),(299,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step9345 : Forces 15 137 12 [1,3,0,0,10,9,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(175,p 0xeba72d464b4a0524e292612929134618830c2),(702,p 0x75d396a2e5a50292712930f2c518828c2),(527,p 0x1d5cb5a8a9294091c318818c2)] ?_
  decide +kernel

theorem step9346 : Forces 15 137 12 [1,3,0,0,10,9,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xeba72d4396918b41728e614729134618830c2),(1,p 0xeba72d4316916b41524e610728f34518828c2),(1,p 0x1d5cb5a888e730b24318818c2)] ?_
  decide +kernel

theorem step9347 : Forces 15 137 12 [1,3,0,0,10,9,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96941524e610728f34518828c2),(434,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9348 : Forces 15 137 12 [1,3,0,0,10,9,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step4250 : Forces 15 137 11 [1,3,0,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step9342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9343⟩, step9344⟩, True.intro⟩, True.intro⟩, step9345⟩, True.intro⟩, step9346⟩, True.intro⟩, step9347⟩, step9348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4251 : Forces 15 137 11 [1,3,0,0,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1d74e5a8b96940a49c524c44f2c518828c2),(238,p 0x1d74e5a8b94940a49c4a4c44f2c518828c2),(238,p 0x1d5cb5a852522c91c318818c2),(239,p 0x74b5ac52522c91c318818c2)] ?_
  decide +kernel

theorem step4252 : Forces 15 137 11 [1,3,0,0,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 10000 [(210,p 0x1d74e5a872d231682a51cc44f34618830c2),(30,p 0x1d74e5a862d22d682a51cc44f34618830c2),(359,p 0x1d74e5a862d22d682a51cc44f34518828c2),(209,p 0x1d74e5a862d22d682a51cc44d34518828c2),(120,p 0x7572d6a2641cc34b24418820c2),(240,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step4253 : Forces 15 137 11 [1,3,0,0,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x1d398b1cc5192d282a49cc44f34518828c2),(172,p 0x1d398b1cc5172d282a49cc44d2c418820c2)] ?_
  decide +kernel

theorem step9349 : Forces 15 137 12 [1,3,0,0,0,9,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step18193 : Forces 15 137 13 [1,3,11,0,0,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step18194 : Forces 15 137 13 [1,3,11,12,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28854 : Forces 15 137 14 [1,3,11,0,12,9,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839478c41852082902),(2,p 0x3a5ad45ca4a0990730739468841842082102),(2,p 0x2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step28855 : Forces 15 137 14 [1,3,11,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step28856 : Forces 15 137 14 [1,3,11,0,12,9,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x74e5a8b94940a49c68a41852082902),(455,p 0x2e5ad45494a02108),(909,p 0x16b58a4a42108),(454,p 0x94a42108)] ?_
  decide +kernel

theorem step28857 : Forces 15 137 14 [1,3,11,0,12,9,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step28858 : Forces 15 137 14 [1,3,11,0,12,9,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step18195 : Forces 15 137 13 [1,3,11,0,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step28854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28855⟩, True.intro⟩, True.intro⟩, step28856⟩, True.intro⟩, step28857⟩, True.intro⟩, step28858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18196 : Forces 15 137 13 [1,3,11,0,0,9,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step18197 : Forces 15 137 13 [1,3,11,0,0,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d316a16b49120e61a58841842082102),(715,p 0xc96b5111ce61a58841842082102),(1071,p 0x16b5911ce61a2108),(1786,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step18198 : Forces 15 137 13 [1,3,11,0,0,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step9350 : Forces 15 137 12 [1,3,11,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step18193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18194⟩, step18195⟩, True.intro⟩, step18196⟩, True.intro⟩, step18197⟩, True.intro⟩, step18198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18199 : Forces 15 137 13 [1,3,0,11,0,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18200 : Forces 15 137 13 [1,3,12,11,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step18201 : Forces 15 137 13 [1,3,0,11,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step18202 : Forces 15 137 13 [1,3,0,11,0,9,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(68,p 0x3a72d464b4a0524e292622414834618830c2),(675,p 0x3a72d464b4a0524e292622394834518828c2),(203,p 0x1d316a2a525025271e314824418820c2),(203,p 0xc96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step18203 : Forces 15 137 13 [1,3,0,11,0,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10002 [(68,p 0x3a72d4396918b41528e622394834618830c2),(67,p 0x3a72d4356916b41528e622394834618830c2),(676,p 0x3a72d4316916b41528e622394834518828c2),(270,p 0xc96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step18204 : Forces 15 137 13 [1,3,0,11,0,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9351 : Forces 15 137 12 [1,3,0,11,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step18199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18200⟩, True.intro⟩, step18201⟩, True.intro⟩, step18202⟩, True.intro⟩, step18203⟩, True.intro⟩, step18204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18205 : Forces 15 137 13 [1,3,0,0,11,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18206 : Forces 15 137 13 [1,3,12,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step18207 : Forces 15 137 13 [1,3,0,12,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28859 : Forces 15 137 14 [1,3,0,0,11,9,12,7,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28860 : Forces 15 137 14 [1,3,13,0,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28861 : Forces 15 137 14 [1,3,0,13,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28862 : Forces 15 137 14 [1,3,0,0,11,9,12,7,13,5,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step28863 : Forces 15 137 14 [1,3,0,0,11,9,12,7,0,5,13,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step18208 : Forces 15 137 13 [1,3,0,0,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step28859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28860⟩, step28861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28862⟩, True.intro⟩, step28863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18209 : Forces 15 137 13 [1,3,0,0,11,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 10007 [(556,p 0x3a72d439691cb41528e612729134618830c2),(555,p 0xb5ac88e730b1c318818c2),(556,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step18210 : Forces 15 137 13 [1,3,0,0,11,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9352 : Forces 15 137 12 [1,3,0,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step18205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18206⟩, step18207⟩, True.intro⟩, True.intro⟩, step18208⟩, True.intro⟩, step18209⟩, True.intro⟩, step18210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9353 : Forces 15 137 12 [1,3,0,0,0,9,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step9354 : Forces 15 137 12 [1,3,0,0,0,9,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step9355 : Forces 15 137 12 [1,3,0,0,0,9,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 9 11 11 13 16 ?_
  decide +kernel

theorem step4254 : Forces 15 137 11 [1,3,0,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step9349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9350⟩, step9351⟩, step9352⟩, True.intro⟩, step9353⟩, True.intro⟩, step9354⟩, True.intro⟩, step9355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2085 : Forces 15 137 10 [1,3,0,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step4247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4248⟩, step4249⟩, step4250⟩, True.intro⟩, step4251⟩, True.intro⟩, step4252⟩, True.intro⟩, step4253⟩, step4254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2086 : Forces 15 137 10 [1,3,0,0,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb5192d2814939544f2c518828c2),(309,p 0x3ae9cb5172d2814939544f2c518828c2),(124,p 0x3ae9cb517292814939544f2c518828c2),(123,p 0x3ae9cb517292814939544d2c518828c2),(309,p 0x3ae9cb517292814939344d2c518828c2),(61,p 0x3ac96b51529281293913cb24418820c2),(62,p 0x1d5cb5a8a92940f3491c318818c2),(124,p 0x7572d6a14948f2c91c318818c2),(61,p 0x398c14948f2c91c318818c2)] ?_
  decide +kernel

theorem step2087 : Forces 15 137 10 [1,3,0,0,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine priced 5002 [(230,p 0x3ae9cb50e5a46ad05d54d134618830c2),(115,p 0x3ae98b50b5a45ad055334d2c518828c2),(115,p 0xeae5ad44cf34b24418820c2),(172,p 0x3a5ad644f3491c318818c2)] ?_
  decide +kernel

theorem step2088 : Forces 15 137 10 [1,3,0,0,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(27,p 0x3a7316398a325a505d544f34518828c2),(782,p 0x3a7316398a325a5055344f34518828c2),(27,p 0x3a7316398a325a5055344d2c518828c2),(119,p 0x3a7316398a2e5a505513cb24418820c2),(66,p 0x398c2e4a5044f3491c318818c2),(53,p 0x398c2a4a5044f3491c318818c2),(67,p 0xd630525244f2c91c318818c2),(13,p 0xc6304a5244f2c91c318818c2),(66,p 0xc6304a523cf2c91c318818c2),(53,p 0x1e318c1c318818c2)] ?_
  decide +kernel

theorem step4255 : Forces 15 137 11 [1,3,0,0,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step4256 : Forces 15 137 11 [1,3,10,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(930,p 0xe9cb51729282a9a268a41852082902),(233,p 0xc96b51529282289a58841842082102),(232,p 0xc96b51529282269a2108),(233,p 0x16b59525281e69a2108)] ?_
  decide +kernel

theorem step9356 : Forces 15 137 12 [1,3,0,10,0,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9357 : Forces 15 137 12 [1,3,11,10,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9358 : Forces 15 137 12 [1,3,0,10,11,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18211 : Forces 15 137 13 [1,3,0,10,0,11,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18212 : Forces 15 137 13 [1,3,12,10,0,11,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18213 : Forces 15 137 13 [1,3,0,10,12,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step18214 : Forces 15 137 13 [1,3,0,10,0,11,12,7,0,5,0,9,6,2] [] Required := by
  refine priced 5000 [(338,p 0x3a72d45cb4a0524e29262239482c518828c2),(101,p 0x3a72d45ca4a0524e25262239482c518828c2),(34,p 0x3a72d45ca4a0524e25261e31482c418820c2),(135,p 0xc96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step18215 : Forces 15 137 13 [1,3,0,10,0,11,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18216 : Forces 15 137 13 [1,3,0,10,0,11,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9359 : Forces 15 137 12 [1,3,0,10,0,11,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18212⟩, True.intro⟩, step18213⟩, True.intro⟩, step18214⟩, True.intro⟩, step18215⟩, True.intro⟩, step18216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9360 : Forces 15 137 12 [1,3,0,10,0,0,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 34 [(1,p 0x74e5a8c96940a49caa2394834518828c2),(1,p 0x74e5a8b96940a49caa239482c518828c2),(1,p 0x74e5a8b96940a49c9a239482c518828c2),(1,p 0x325ad454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step9361 : Forces 15 137 12 [1,3,0,10,0,0,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 10001 [(333,p 0x74e5a872d235682aaa6414834618830c2),(334,p 0x74e5a862d22d682a9a231482c518828c2),(333,p 0x192d6a2689a294824418820c2),(333,p 0x2d6b2279a29481c318818c2)] ?_
  decide +kernel

theorem step9362 : Forces 15 137 12 [1,3,0,10,0,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4257 : Forces 15 137 11 [1,3,0,10,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step9356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9357⟩, True.intro⟩, step9358⟩, step9359⟩, step9360⟩, True.intro⟩, step9361⟩, True.intro⟩, step9362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9363 : Forces 15 137 12 [1,3,0,0,10,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9364 : Forces 15 137 12 [1,3,11,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step9365 : Forces 15 137 12 [1,3,0,11,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(112,p 0x74e5a8d989415549314418834618830c2),(562,p 0x74e5a8c9694154c8314398834518828c2),(225,p 0x74e5a8b9494154c831439882c518828c2),(337,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step18217 : Forces 15 137 13 [1,3,0,0,10,11,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18218 : Forces 15 137 13 [1,3,12,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18219 : Forces 15 137 13 [1,3,0,12,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28864 : Forces 15 137 14 [1,3,0,0,10,11,12,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28865 : Forces 15 137 14 [1,3,13,0,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28866 : Forces 15 137 14 [1,3,0,13,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step28867 : Forces 15 137 14 [1,3,0,0,10,11,12,7,13,5,0,9,6,2] [] Required := by
  refine priced 5002 [(326,p 0x3a72d4316916b40f34518828c2),(109,p 0x1d396a16b48f34518828c2),(217,p 0xb96b5091c318818c2)] ?_
  decide +kernel

theorem step28868 : Forces 15 137 14 [1,3,0,0,10,11,12,7,0,5,13,9,6,2] [] Required := by
  refine collision 5 8 10 14 30 ?_
  decide +kernel

theorem step18220 : Forces 15 137 13 [1,3,0,0,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step28864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28865⟩, step28866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28867⟩, True.intro⟩, step28868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18221 : Forces 15 137 13 [1,3,0,0,10,11,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18222 : Forces 15 137 13 [1,3,0,0,10,11,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9366 : Forces 15 137 12 [1,3,0,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18218⟩, step18219⟩, True.intro⟩, True.intro⟩, step18220⟩, True.intro⟩, step18221⟩, True.intro⟩, step18222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9367 : Forces 15 137 12 [1,3,0,0,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 9999 [(392,p 0x74e5a8c96940a49ca90628f2c518828c2),(392,p 0x74e5a8b94940a49c990628f2c518828c2),(196,p 0x74e5a8b94940a49c890628d2c518828c2),(393,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step9368 : Forces 15 137 12 [1,3,0,0,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x74e5a862d22d682a990628f34518828c2),(1,p 0x172d6a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step9369 : Forces 15 137 12 [1,3,0,0,10,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4258 : Forces 15 137 11 [1,3,0,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step9363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9364⟩, step9365⟩, True.intro⟩, step9366⟩, step9367⟩, True.intro⟩, step9368⟩, True.intro⟩, step9369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9370 : Forces 15 137 12 [1,3,0,0,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9371 : Forces 15 137 12 [1,3,11,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step18223 : Forces 15 137 13 [1,3,0,11,0,10,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18224 : Forces 15 137 13 [1,3,12,11,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18225 : Forces 15 137 13 [1,3,0,11,12,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28869 : Forces 15 137 14 [1,3,0,11,0,10,12,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28870 : Forces 15 137 14 [1,3,13,11,0,10,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28871 : Forces 15 137 14 [1,3,0,11,13,10,12,7,0,5,0,9,6,2] [] Required := by
  refine priced 51 [(3,p 0x74e5a8b96940a49c524c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x325ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step28872 : Forces 15 137 14 [1,3,0,11,0,10,12,7,13,5,0,9,6,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d22d6822394834518828c2),(278,p 0x192d6a1a294824418820c2)] ?_
  decide +kernel

theorem step28873 : Forces 15 137 14 [1,3,0,11,0,10,12,7,0,5,13,9,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step18226 : Forces 15 137 13 [1,3,0,11,0,10,12,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step28869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28870⟩, True.intro⟩, step28871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28872⟩, True.intro⟩, step28873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18227 : Forces 15 137 13 [1,3,0,11,0,10,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18228 : Forces 15 137 13 [1,3,0,11,0,10,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9372 : Forces 15 137 12 [1,3,0,11,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18224⟩, True.intro⟩, step18225⟩, True.intro⟩, step18226⟩, True.intro⟩, step18227⟩, True.intro⟩, step18228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18229 : Forces 15 137 13 [1,3,0,0,11,10,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18230 : Forces 15 137 13 [1,3,12,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18231 : Forces 15 137 13 [1,3,0,12,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(417,p 0x3a72d46cc4a0a94730939441c834618830c2),(416,p 0x3a72d464b4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step28874 : Forces 15 137 14 [1,3,0,0,11,10,12,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28875 : Forces 15 137 14 [1,3,13,0,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28876 : Forces 15 137 14 [1,3,0,13,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine priced 51 [(3,p 0x74e5a8b96940a49c524c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x325ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step28877 : Forces 15 137 14 [1,3,0,0,11,10,12,7,13,5,0,9,6,2] [] Required := by
  refine priced 5002 [(326,p 0x3a72d4316916b40f34518828c2),(109,p 0x1d396a16b48f34518828c2),(217,p 0xb96b5091c318818c2)] ?_
  decide +kernel

theorem step28878 : Forces 15 137 14 [1,3,0,0,11,10,12,7,0,5,13,9,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step18232 : Forces 15 137 13 [1,3,0,0,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step28874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28875⟩, step28876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28877⟩, True.intro⟩, step28878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18233 : Forces 15 137 13 [1,3,0,0,11,10,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18234 : Forces 15 137 13 [1,3,0,0,11,10,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9373 : Forces 15 137 12 [1,3,0,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18230⟩, step18231⟩, True.intro⟩, True.intro⟩, step18232⟩, True.intro⟩, step18233⟩, True.intro⟩, step18234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18235 : Forces 15 137 13 [1,3,0,0,0,10,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step18236 : Forces 15 137 13 [1,3,12,0,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18237 : Forces 15 137 13 [1,3,0,12,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 5000 [(338,p 0x3a72d45cb4a0524e29262239482c518828c2),(101,p 0x3a72d45ca4a0524e25262239482c518828c2),(34,p 0x3a72d45ca4a0524e25261e31482c418820c2),(135,p 0xc96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step18238 : Forces 15 137 13 [1,3,0,0,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 10003 [(513,p 0x1d396a2e5a50292714930f2c518828c2),(513,p 0x1d396a2e5250292712930d2c518828c2),(256,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step18239 : Forces 15 137 13 [1,3,0,0,0,10,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step18240 : Forces 15 137 13 [1,3,0,0,0,10,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step9374 : Forces 15 137 12 [1,3,0,0,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step18235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18236⟩, step18237⟩, step18238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18239⟩, True.intro⟩, step18240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9375 : Forces 15 137 12 [1,3,0,0,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 9999 [(357,p 0x74e5a872d231682a51cc44f34618830c2),(357,p 0x74e5a86ad22d682a51cc44f34518828c2),(715,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9376 : Forces 15 137 12 [1,3,0,0,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4259 : Forces 15 137 11 [1,3,0,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step9370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9371⟩, step9372⟩, step9373⟩, True.intro⟩, step9374⟩, True.intro⟩, step9375⟩, True.intro⟩, step9376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4260 : Forces 15 137 11 [1,3,0,0,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step4261 : Forces 15 137 11 [1,3,0,0,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step4262 : Forces 15 137 11 [1,3,0,0,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 9 11 11 13 15 ?_
  decide +kernel

theorem step2089 : Forces 15 137 10 [1,3,0,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step4255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4256⟩, step4257⟩, step4258⟩, step4259⟩, step4260⟩, True.intro⟩, step4261⟩, True.intro⟩, step4262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1387 : Forces 15 137 9 [1,3,0,0,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step2081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2082⟩, step2083⟩, step2084⟩, step2085⟩, step2086⟩, True.intro⟩, step2087⟩, True.intro⟩, step2088⟩, step2089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step846 : Forces 15 137 8 [1,3,0,0,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1387
  decide +kernel

theorem step847 : Forces 15 137 8 [1,3,0,0,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 10000 [(130,p 0x75d396a1cb4975d54cf34618830c2),(649,p 0x75d396a1ab49755544f34518828c2),(130,p 0x3ab96b51544f34b24418820c2),(130,p 0xe96b59344f34b1c318818c2),(260,p 0x1ac6113cd2c91c318818c2),(130,p 0x39ce)] ?_
  decide +kernel

theorem step848 : Forces 15 137 8 [1,3,0,0,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 10002 [(835,p 0x74e62c731465755344f34518828c2),(108,p 0x74e62c73145d75533cb24418820c2),(19,p 0x74e62c63145d344f34924418820c2),(28,p 0x73185d344f3491c318818c2),(145,p 0x731855344f3491c318818c2),(28,p 0xc630aa288e63091c318818c2),(24,p 0x8a2398c1c318818c2),(28,p 0x1e398c1c318818c2)] ?_
  decide +kernel

end Pure15L137
