import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87802 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87803 : Forces 17 181 15 [1,3,14,0,0,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step108240 : Forces 17 181 16 [1,3,0,14,0,8,0,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step108241 : Forces 17 181 16 [1,3,15,14,0,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step108242 : Forces 17 181 16 [1,3,0,14,15,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(416,p 0x2141ac3a6ad464b4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step136421 : Forces 17 181 17 [1,3,0,14,0,8,15,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136422 : Forces 17 181 17 [1,3,16,14,0,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a525025271e3148),(1666,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step136423 : Forces 17 181 17 [1,3,0,14,16,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312814938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c524c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step160684 : Forces 17 181 18 [1,3,0,14,0,8,15,12,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160685 : Forces 17 181 18 [1,3,17,14,0,8,15,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step160686 : Forces 17 181 18 [1,3,0,14,17,8,15,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160687 : Forces 17 181 18 [1,3,0,14,0,8,15,12,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step160688 : Forces 17 181 18 [1,3,0,14,0,8,15,12,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step136424 : Forces 17 181 17 [1,3,0,14,0,8,15,12,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160685⟩, True.intro⟩, step160686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160687⟩, True.intro⟩, step160688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136425 : Forces 17 181 17 [1,3,0,14,0,8,15,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136426 : Forces 17 181 17 [1,3,0,14,0,8,15,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108243 : Forces 17 181 16 [1,3,0,14,0,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136422⟩, True.intro⟩, step136423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136424⟩, True.intro⟩, step136425⟩, True.intro⟩, step136426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136427 : Forces 17 181 17 [1,3,0,14,0,8,0,12,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136428 : Forces 17 181 17 [1,3,16,14,0,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x109ed619316a16b49320e61e3148),(769,p 0x109cd619316a16b49120e61a3148),(2308,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step136429 : Forces 17 181 17 [1,3,0,14,16,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136430 : Forces 17 181 17 [1,3,0,14,0,8,16,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136431 : Forces 17 181 17 [1,3,0,14,0,8,0,12,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51528e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step136432 : Forces 17 181 17 [1,3,0,14,0,8,0,12,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108244 : Forces 17 181 16 [1,3,0,14,0,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136428⟩, True.intro⟩, step136429⟩, True.intro⟩, step136430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136431⟩, True.intro⟩, step136432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108245 : Forces 17 181 16 [1,3,0,14,0,8,0,12,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac20d58e6a8c98941728e626414834618830c2),(476,p 0x2141ac20d58e6a8c98941528e622394834618830c2),(238,p 0x12948739c294a1c318818c2),(715,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step108246 : Forces 17 181 16 [1,3,0,14,0,8,0,12,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step87804 : Forces 17 181 15 [1,3,0,14,0,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108241⟩, True.intro⟩, step108242⟩, True.intro⟩, step108243⟩, True.intro⟩, step108244⟩, True.intro⟩, step108245⟩, True.intro⟩, step108246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108247 : Forces 17 181 16 [1,3,0,0,14,8,0,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step108248 : Forces 17 181 16 [1,3,15,0,14,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step108249 : Forces 17 181 16 [1,3,0,15,14,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(416,p 0x2141ac3a6ad464b4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step136433 : Forces 17 181 17 [1,3,0,0,14,8,15,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136434 : Forces 17 181 17 [1,3,16,0,14,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step136435 : Forces 17 181 17 [1,3,0,16,14,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b109cb519312814938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c524c34618830c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step136436 : Forces 17 181 17 [1,3,0,0,14,8,15,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step136437 : Forces 17 181 17 [1,3,0,0,14,8,15,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step136438 : Forces 17 181 17 [1,3,0,0,14,8,15,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108250 : Forces 17 181 16 [1,3,0,0,14,8,15,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136434⟩, step136435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136436⟩, True.intro⟩, step136437⟩, True.intro⟩, step136438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136439 : Forces 17 181 17 [1,3,0,0,14,8,0,12,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136440 : Forces 17 181 17 [1,3,16,0,14,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(454,p 0x8506b0c98b50b5a4990730739468841842082102),(1364,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step136441 : Forces 17 181 17 [1,3,0,16,14,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step136442 : Forces 17 181 17 [1,3,0,0,14,8,16,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136443 : Forces 17 181 17 [1,3,0,0,14,8,0,12,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd51728e612729134618830c2)] ?_
  decide +kernel

theorem step136444 : Forces 17 181 17 [1,3,0,0,14,8,0,12,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108251 : Forces 17 181 16 [1,3,0,0,14,8,0,12,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136440⟩, step136441⟩, True.intro⟩, True.intro⟩, step136442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136443⟩, True.intro⟩, step136444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108252 : Forces 17 181 16 [1,3,0,0,14,8,0,12,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step108253 : Forces 17 181 16 [1,3,0,0,14,8,0,12,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step87805 : Forces 17 181 15 [1,3,0,0,14,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108248⟩, step108249⟩, True.intro⟩, True.intro⟩, step108250⟩, True.intro⟩, step108251⟩, True.intro⟩, step108252⟩, True.intro⟩, step108253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108254 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108255 : Forces 17 181 16 [1,3,15,0,0,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136445 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136446 : Forces 17 181 17 [1,3,16,15,0,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step160689 : Forces 17 181 18 [1,3,0,15,16,8,14,12,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step160690 : Forces 17 181 18 [1,3,17,15,16,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a5250),(3333,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step160691 : Forces 17 181 18 [1,3,0,15,16,8,14,12,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step160692 : Forces 17 181 18 [1,3,0,15,16,8,14,12,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160693 : Forces 17 181 18 [1,3,0,15,16,8,14,12,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136447 : Forces 17 181 17 [1,3,0,15,16,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160691⟩, True.intro⟩, step160692⟩, True.intro⟩, step160693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160694 : Forces 17 181 18 [1,3,0,15,0,8,14,12,16,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160695 : Forces 17 181 18 [1,3,17,15,0,8,14,12,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d42d691e3148),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step160696 : Forces 17 181 18 [1,3,0,15,17,8,14,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160697 : Forces 17 181 18 [1,3,0,15,0,8,14,12,16,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160698 : Forces 17 181 18 [1,3,0,15,0,8,14,12,16,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step136448 : Forces 17 181 17 [1,3,0,15,0,8,14,12,16,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160695⟩, True.intro⟩, step160696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160697⟩, True.intro⟩, step160698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136449 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136450 : Forces 17 181 17 [1,3,0,15,0,8,14,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108256 : Forces 17 181 16 [1,3,0,15,0,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136446⟩, True.intro⟩, step136447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136448⟩, True.intro⟩, step136449⟩, True.intro⟩, step136450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136451 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136452 : Forces 17 181 17 [1,3,16,0,15,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step160699 : Forces 17 181 18 [1,3,0,16,15,8,14,12,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step160700 : Forces 17 181 18 [1,3,17,16,15,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step160701 : Forces 17 181 18 [1,3,0,16,15,8,14,12,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step160702 : Forces 17 181 18 [1,3,0,16,15,8,14,12,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step160703 : Forces 17 181 18 [1,3,0,16,15,8,14,12,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136453 : Forces 17 181 17 [1,3,0,16,15,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160701⟩, True.intro⟩, step160702⟩, True.intro⟩, step160703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136454 : Forces 17 181 17 [1,3,0,0,15,8,14,12,16,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step136455 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136456 : Forces 17 181 17 [1,3,0,0,15,8,14,12,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108257 : Forces 17 181 16 [1,3,0,0,15,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136452⟩, step136453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136454⟩, True.intro⟩, step136455⟩, True.intro⟩, step136456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136457 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136458 : Forces 17 181 17 [1,3,16,0,0,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step160704 : Forces 17 181 18 [1,3,0,16,0,8,14,12,15,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160705 : Forces 17 181 18 [1,3,17,16,0,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 36 ?_
  decide +kernel

theorem step160706 : Forces 17 181 18 [1,3,0,16,17,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160707 : Forces 17 181 18 [1,3,0,16,0,8,14,12,15,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160708 : Forces 17 181 18 [1,3,0,16,0,8,14,12,15,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step136459 : Forces 17 181 17 [1,3,0,16,0,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160705⟩, True.intro⟩, step160706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160707⟩, True.intro⟩, step160708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136460 : Forces 17 181 17 [1,3,0,0,16,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136461 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136462 : Forces 17 181 17 [1,3,0,0,0,8,14,12,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108258 : Forces 17 181 16 [1,3,0,0,0,8,14,12,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136458⟩, step136459⟩, step136460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136461⟩, True.intro⟩, step136462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108259 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step108260 : Forces 17 181 16 [1,3,0,0,0,8,14,12,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87806 : Forces 17 181 15 [1,3,0,0,0,8,14,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108255⟩, step108256⟩, step108257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108258⟩, True.intro⟩, step108259⟩, True.intro⟩, step108260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108261 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108262 : Forces 17 181 16 [1,3,15,0,0,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step136463 : Forces 17 181 17 [1,3,0,15,0,8,0,12,14,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136464 : Forces 17 181 17 [1,3,16,15,0,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step160709 : Forces 17 181 18 [1,3,0,15,16,8,0,12,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step160710 : Forces 17 181 18 [1,3,17,15,16,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step173361 : Forces 17 181 19 [1,3,0,15,16,8,17,12,14,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173362 : Forces 17 181 19 [1,3,18,15,16,8,17,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 52 ?_
  decide +kernel

theorem step173363 : Forces 17 181 19 [1,3,0,15,16,8,17,12,14,9,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step173364 : Forces 17 181 19 [1,3,0,15,16,8,17,12,14,9,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step160711 : Forces 17 181 18 [1,3,0,15,16,8,17,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173363⟩, True.intro⟩, step173364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160712 : Forces 17 181 18 [1,3,0,15,16,8,0,12,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160713 : Forces 17 181 18 [1,3,0,15,16,8,0,12,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136465 : Forces 17 181 17 [1,3,0,15,16,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160712⟩, True.intro⟩, step160713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160714 : Forces 17 181 18 [1,3,0,15,0,8,16,12,14,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160715 : Forces 17 181 18 [1,3,17,15,0,8,16,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step173365 : Forces 17 181 19 [1,3,0,15,17,8,16,12,14,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173366 : Forces 17 181 19 [1,3,18,15,17,8,16,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 2 5 5 9 50 ?_
  decide +kernel

theorem step173367 : Forces 17 181 19 [1,3,0,15,17,8,16,12,14,9,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step173368 : Forces 17 181 19 [1,3,0,15,17,8,16,12,14,9,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160716 : Forces 17 181 18 [1,3,0,15,17,8,16,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173367⟩, True.intro⟩, step173368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160717 : Forces 17 181 18 [1,3,0,15,0,8,16,12,14,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step160718 : Forces 17 181 18 [1,3,0,15,0,8,16,12,14,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136466 : Forces 17 181 17 [1,3,0,15,0,8,16,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160715⟩, True.intro⟩, step160716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160717⟩, True.intro⟩, step160718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136467 : Forces 17 181 17 [1,3,0,15,0,8,0,12,14,9,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136468 : Forces 17 181 17 [1,3,0,15,0,8,0,12,14,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step108263 : Forces 17 181 16 [1,3,0,15,0,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136464⟩, True.intro⟩, step136465⟩, True.intro⟩, step136466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136467⟩, True.intro⟩, step136468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108264 : Forces 17 181 16 [1,3,0,0,15,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step108265 : Forces 17 181 16 [1,3,0,0,0,8,15,12,14,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step108266 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,9,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b0835639aa2e51cc44f34618830c2),(344,p 0x35ad2239cc3491c318818c2),(345,p 0x739c59218c6),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step108267 : Forces 17 181 16 [1,3,0,0,0,8,0,12,14,9,0,10,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step87807 : Forces 17 181 15 [1,3,0,0,0,8,0,12,14,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108262⟩, step108263⟩, step108264⟩, True.intro⟩, step108265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108266⟩, True.intro⟩, step108267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87808 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51931282e51cc44f34618830c2),(357,p 0x94a439ce2c91c318818c2),(358,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step87809 : Forces 17 181 15 [1,3,0,0,0,8,0,12,0,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71354 : Forces 17 181 14 [1,3,0,0,0,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step87802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87803⟩, step87804⟩, step87805⟩, True.intro⟩, step87806⟩, True.intro⟩, step87807⟩, True.intro⟩, step87808⟩, True.intro⟩, step87809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52492 : Forces 17 181 13 [1,3,0,0,0,8,0,12,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71354
  decide +kernel

end Pure17L181
