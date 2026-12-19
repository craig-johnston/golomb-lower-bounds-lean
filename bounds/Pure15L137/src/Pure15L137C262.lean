import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7018 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15870 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15871 : Forces 15 137 12 [1,6,10,11,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step27725 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step27726 : Forces 15 137 13 [1,6,10,12,11,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step27727 : Forces 15 137 13 [1,6,10,0,11,4,12,8,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step34875 : Forces 15 137 14 [1,6,10,0,11,4,0,8,12,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34876 : Forces 15 137 14 [1,6,10,13,11,4,0,8,12,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34877 : Forces 15 137 14 [1,6,10,0,11,4,13,8,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34878 : Forces 15 137 14 [1,6,10,0,11,4,0,8,12,13,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34879 : Forces 15 137 14 [1,6,10,0,11,4,0,8,12,0,9,13,3,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step27728 : Forces 15 137 13 [1,6,10,0,11,4,0,8,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step34875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34876⟩, True.intro⟩, True.intro⟩, step34877⟩, True.intro⟩, True.intro⟩, step34878⟩, True.intro⟩, step34879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27729 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,12,9,0,3,2] [] Required := by
  refine priced 10001 [(108,p 0x74e62c731474b4a0b94730939478c41862083102),(215,p 0x74e62c73145cb4a0a94730939478c41862083102),(179,p 0x74e62c73145cb4a0992730839468c41852082902),(573,p 0x74e62c73145cb4a0992730839468a41842082102)] ?_
  decide +kernel

theorem step27730 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15872 : Forces 15 137 12 [1,6,10,0,11,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27726⟩, True.intro⟩, True.intro⟩, step27727⟩, True.intro⟩, step27728⟩, step27729⟩, True.intro⟩, step27730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15873 : Forces 15 137 12 [1,6,10,0,0,4,11,8,0,0,9,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xe9cc5995ca4a04a4e25262268a41842082102)] ?_
  decide +kernel

theorem step27731 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27732 : Forces 15 137 13 [1,6,10,12,0,4,0,8,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27733 : Forces 15 137 13 [1,6,10,0,12,4,0,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27734 : Forces 15 137 13 [1,6,10,0,0,4,12,8,11,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step27735 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,12,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27736 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15874 : Forces 15 137 12 [1,6,10,0,0,4,0,8,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27732⟩, step27733⟩, True.intro⟩, step27734⟩, True.intro⟩, True.intro⟩, step27735⟩, True.intro⟩, step27736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15875 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,11,9,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15876 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7019 : Forces 15 137 11 [1,6,10,0,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step15870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15871⟩, step15872⟩, True.intro⟩, step15873⟩, True.intro⟩, step15874⟩, step15875⟩, True.intro⟩, step15876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7020 : Forces 15 137 11 [1,6,0,10,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step7021 : Forces 15 137 11 [1,6,0,0,10,4,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(405,p 0x1d398b3ae96941528e612728f34618830c2),(136,p 0x1d398b3ac96941528e612728f34618830c2),(135,p 0x1d398b3ac96941524e612728f34618830c2),(405,p 0x1d398b2ea92941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step7022 : Forces 15 137 11 [1,6,0,0,0,4,10,8,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(869,p 0x1d398b32b94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step15877 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step15878 : Forces 15 137 12 [1,6,11,0,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step15879 : Forces 15 137 12 [1,6,0,11,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step15880 : Forces 15 137 12 [1,6,0,0,11,4,0,8,10,0,9,0,3,2] [] Required := by
  refine priced 10001 [(357,p 0xe9cc59d394916a41528e612728f34618830c2),(179,p 0xe9cc59d394916a41524e612728f34618830c2),(357,p 0xe9cc5992d4914a41324e610728d2c418820c2),(178,p 0x74e62cb94a49120e60e728b24318818c2)] ?_
  decide +kernel

theorem step15881 : Forces 15 137 12 [1,6,0,0,0,4,11,8,10,0,9,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15882 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,11,9,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xe9cc58e628731239882e59cc4cf34618830c2),(1,p 0x74e62c731431892a49cc44f34518828c2)] ?_
  decide +kernel

theorem step15883 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,0,9,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1729492239cc34b1c318818c2)] ?_
  decide +kernel

theorem step7023 : Forces 15 137 11 [1,6,0,0,0,4,0,8,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step15877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15878⟩, step15879⟩, step15880⟩, True.intro⟩, step15881⟩, True.intro⟩, True.intro⟩, step15882⟩, True.intro⟩, step15883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7024 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,10,9,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step7025 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,0,9,10,3,2] [] Required := by
  refine priced 9998 [(25,p 0x75d39282a49cc4d134618830c2),(274,p 0x75d39282a49cc4cf34618830c2),(24,p 0x75931282a49cc4cf34618830c2),(224,p 0x65729282641cc44d24418820c2),(174,p 0x65529282641cc44d24418820c2),(224,p 0x65529282641cc3cd24418820c2),(224,p 0x5d529282241cc34d24418820c2),(348,p 0x5d325282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step2894 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step7018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7019⟩, step7020⟩, step7021⟩, True.intro⟩, step7022⟩, True.intro⟩, step7023⟩, step7024⟩, True.intro⟩, step7025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7026 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7027 : Forces 15 137 11 [1,6,10,0,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(667,p 0xeb6b94941120e61e68a41842082102),(666,p 0xeaea94941120e61a68841842082102),(1334,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7028 : Forces 15 137 11 [1,6,0,10,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(133,p 0xebae9a941528e626414834618830c2),(67,p 0xebae98941528e626414834618830c2),(133,p 0xebae96941528e622414834618830c2),(67,p 0xebae96941528e622394834618830c2),(67,p 0xeb6a94941320e61e314824418820c2),(733,p 0xeaea94941320e61e314824418820c2),(67,p 0xeaea94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step7029 : Forces 15 137 11 [1,6,0,0,10,4,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 11 14 14 ?_
  decide +kernel

theorem step7030 : Forces 15 137 11 [1,6,0,0,0,4,10,8,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 11 14 14 ?_
  decide +kernel

theorem step7031 : Forces 15 137 11 [1,6,0,0,0,4,0,8,10,0,0,9,3,2] [] Required := by
  refine priced 10004 [(388,p 0xeba729235482a51cc4d134618830c2),(77,p 0xeb65a9229482649cc3cd24418820c2),(543,p 0xeae529229482641cc3cd24418820c2),(77,p 0xeae529229482641cc34d24418820c2),(78,p 0x65529491e39cc3491c318818c2),(310,p 0x5d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step15884 : Forces 15 137 12 [1,6,0,0,0,4,0,8,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15885 : Forces 15 137 12 [1,6,11,0,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x74c5a8a94941120e61e68841842082102),(714,p 0xb5aca9294111ce61a2108),(714,p 0x2d6b2a4a501ce71a2108)] ?_
  decide +kernel

theorem step15886 : Forces 15 137 12 [1,6,0,11,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(186,p 0x74c5a8a94941320e61e314824418820c2),(555,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step15887 : Forces 15 137 12 [1,6,0,0,11,4,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(526,p 0x74e5a8e96941528e612729134618830c2),(527,p 0x74b5a8a94941120e60e728d24318818c2),(526,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step15888 : Forces 15 137 12 [1,6,0,0,0,4,11,8,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(135,p 0x74e5a8c96940a49c524c4d13c618830c2),(541,p 0x74e5a8b94940a49c524c44f2c418820c2),(540,p 0x3a62d454a4a04a4e3cd24418820c2),(203,p 0x2d6b2a4a503491c318818c2),(203,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step15889 : Forces 15 137 12 [1,6,0,0,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step15890 : Forces 15 137 12 [1,6,0,0,0,4,0,8,0,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7032 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step15884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15885⟩, step15886⟩, step15887⟩, True.intro⟩, step15888⟩, True.intro⟩, step15889⟩, True.intro⟩, step15890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7033 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,0,10,9,3,2] [] Required := by
  refine priced 9998 [(25,p 0x75d39282a49cc4d134618830c2),(274,p 0x75d39282a49cc4cf34618830c2),(24,p 0x75931282a49cc4cf34618830c2),(224,p 0x65729282641cc44d24418820c2),(174,p 0x65529282641cc44d24418820c2),(224,p 0x65529282641cc3cd24418820c2),(224,p 0x5d529282241cc34d24418820c2),(348,p 0x5d325282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step2895 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7027⟩, step7028⟩, step7029⟩, True.intro⟩, step7030⟩, True.intro⟩, step7031⟩, step7032⟩, step7033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1620 : Forces 15 137 9 [1,6,0,0,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 9997 [(444,p 0x75d74e524baa51cc4cf34618830c2),(223,p 0x75d5cb524aa649cc3cd24418820c2),(444,p 0x75d5cb524aa641cc3cd24418820c2),(222,p 0x75754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step2896 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7034 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e62278c41852082902),(2,p 0x3ae96b51755320e61e68841842082102),(2,p 0xe96b5954d11ce61a2108)] ?_
  decide +kernel

theorem step7035 : Forces 15 137 11 [1,6,9,10,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(615,p 0x1d74e5a8daea9473111ca40c51862883142),(154,p 0x75d396a2eaa241cc3462902946),(616,p 0xeae5ad4553447398314a)] ?_
  decide +kernel

theorem step7036 : Forces 15 137 11 [1,6,9,0,10,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x1d74e5a8caea92730839478c41862083102),(517,p 0xeae5ad45534473982108)] ?_
  decide +kernel

theorem step15891 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e25062278c41852082902),(2,p 0x1d74b5a8baa4a0e21061e68841842082102),(2,p 0x3a5ad655321071a2108)] ?_
  decide +kernel

theorem step15892 : Forces 15 137 12 [1,6,9,11,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(326,p 0xeba72d465729071483111ca40e51862883142),(978,p 0x1d74b5a8baa4a0e21061e3148),(73,p 0x1d74b5a8aa6420e21061e3148),(36,p 0x7572d6a2a9908388418314a),(109,p 0x3a5ad6548420294a)] ?_
  decide +kernel

theorem step15893 : Forces 15 137 12 [1,6,9,0,11,4,10,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15894 : Forces 15 137 12 [1,6,9,0,0,4,10,11,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0xeba72d45ca4a04a4e25262268a41842082102),(2,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step15895 : Forces 15 137 12 [1,6,9,0,0,4,10,0,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xeba72d439692e5a0e29062678e41862083102),(416,p 0xeba5ad42d692a4a0e25061e68841842082102),(834,p 0xeae5ad444841c6922106)] ?_
  decide +kernel

theorem step27737 : Forces 15 137 13 [1,6,9,0,0,4,10,0,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e25062278c41852082902),(2,p 0x74e62cbaa4a0e21061e68841842082102),(2,p 0x731855321071a2108)] ?_
  decide +kernel

theorem step27738 : Forces 15 137 13 [1,6,9,12,0,4,10,0,0,8,11,0,3,2] [] Required := by
  refine priced 10002 [(122,p 0x74e62c731475729071483111ca40e51862883142),(366,p 0x74e62c731465729071483111ca40c51862883142),(610,p 0x74e62cbaa4a0e21061e3148),(243,p 0x1d358b2a9908388418314a)] ?_
  decide +kernel

theorem step27739 : Forces 15 137 13 [1,6,9,0,12,4,10,0,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27740 : Forces 15 137 13 [1,6,9,0,0,4,10,12,0,8,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x74e62c73145cb4a0524e29262278c41852082902),(1,p 0x74e62c73145ca4a04a4e25262268a41842082102),(2,p 0x73185494a06922106)] ?_
  decide +kernel

theorem step27741 : Forces 15 137 13 [1,6,9,0,0,4,10,0,12,8,11,0,3,2] [] Required := by
  refine priced 10000 [(423,p 0x74e62c731439892e5a0e2d062278c41862083102),(281,p 0x74e62c731439892e520e29062278c41862083102),(141,p 0x3a7316358a2a4a0e25061e58841842082102),(141,p 0x1cc61321071a2108)] ?_
  decide +kernel

theorem step27742 : Forces 15 137 13 [1,6,9,0,0,4,10,0,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15896 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step27737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27738⟩, step27739⟩, True.intro⟩, True.intro⟩, step27740⟩, step27741⟩, True.intro⟩, True.intro⟩, step27742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15897 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7037 : Forces 15 137 11 [1,6,9,0,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15892⟩, step15893⟩, True.intro⟩, True.intro⟩, step15894⟩, step15895⟩, True.intro⟩, step15896⟩, step15897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15898 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step15899 : Forces 15 137 12 [1,6,9,11,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step15900 : Forces 15 137 12 [1,6,9,0,11,4,0,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15901 : Forces 15 137 12 [1,6,9,0,0,4,11,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step15902 : Forces 15 137 12 [1,6,9,0,0,4,0,10,11,8,0,0,3,2] [] Required := by
  refine priced 9997 [(247,p 0xeba72d4396916b41728e62678c41862083102),(370,p 0xeba72d4396916b41528e62278c41862083102),(124,p 0x3ab96b51120e61a48841842082102),(740,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step15903 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,8,11,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15904 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7038 : Forces 15 137 11 [1,6,9,0,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15899⟩, step15900⟩, True.intro⟩, step15901⟩, True.intro⟩, step15902⟩, True.intro⟩, step15903⟩, step15904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7039 : Forces 15 137 11 [1,6,9,0,0,4,0,0,10,8,0,0,3,2] [] Required := by
  refine priced 10003 [(145,p 0x1d74e5a872d25d728e62678e41862083102),(435,p 0x1d74e5a872d25d528e62278c41862083102),(145,p 0x1d74b5a85ad255324e61e68841842082102),(724,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step15905 : Forces 15 137 12 [1,6,9,0,0,4,0,0,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5195d524e62278c41852082902),(2,p 0xe9cc59755320e61e68841842082102),(2,p 0x1cc6154d11ce61a2108)] ?_
  decide +kernel

theorem step15906 : Forces 15 137 12 [1,6,9,11,0,4,0,0,0,8,10,0,3,2] [] Required := by
  refine priced 41 [(2,p 0xe9cc58e628eaea9473111ca40c51862883142),(1,p 0xe9cc58e628caea9273111ca40c51852882942),(1,p 0x1d398b18c51755120e61a3148)] ?_
  decide +kernel

theorem step15907 : Forces 15 137 12 [1,6,9,0,11,4,0,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15908 : Forces 15 137 12 [1,6,9,0,0,4,11,0,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step15909 : Forces 15 137 12 [1,6,9,0,0,4,0,11,0,8,10,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15910 : Forces 15 137 12 [1,6,9,0,0,4,0,0,11,8,10,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step15911 : Forces 15 137 12 [1,6,9,0,0,4,0,0,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7040 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step15905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15906⟩, step15907⟩, True.intro⟩, step15908⟩, step15909⟩, step15910⟩, True.intro⟩, True.intro⟩, step15911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7041 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2897 : Forces 15 137 10 [1,6,9,0,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7035⟩, step7036⟩, True.intro⟩, step7037⟩, step7038⟩, step7039⟩, True.intro⟩, step7040⟩, step7041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7042 : Forces 15 137 11 [1,6,0,9,0,4,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step7043 : Forces 15 137 11 [1,6,10,9,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(615,p 0x1d74e5a8daea9473111ca40c51862883142),(154,p 0x75d396a2eaa241cc3462902946),(616,p 0xeae5ad4553447398314a)] ?_
  decide +kernel

theorem step7044 : Forces 15 137 11 [1,6,0,9,10,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8caea92730839439c834518828c2),(434,p 0x1d2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step15912 : Forces 15 137 12 [1,6,0,9,0,4,10,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step15913 : Forces 15 137 12 [1,6,11,9,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(326,p 0xeba72d465729071483111ca40e51862883142),(978,p 0x1d74b5a8baa4a0e21061e3148),(73,p 0x1d74b5a8aa6420e21061e3148),(36,p 0x7572d6a2a9908388418314a),(109,p 0x3a5ad6548420294a)] ?_
  decide +kernel

theorem step15914 : Forces 15 137 12 [1,6,0,9,11,4,10,0,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0xeba72d47572907148309414420834618830c2),(436,p 0x75d396a3ab94838a418420a34618830c2),(84,p 0x75d396a32b94838a418420a34618830c2),(150,p 0x75d396a2ea94838a418420a2c418820c2),(48,p 0x3ac96b51554841c420c24418820c2),(239,p 0x3ac96b51544841c420c24318818c2),(105,p 0xe96b59544841c420c24318818c2),(36,p 0x1cc60842018c6),(379,p 0x4210)] ?_
  decide +kernel

theorem step15915 : Forces 15 137 12 [1,6,0,9,0,4,10,11,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step15916 : Forces 15 137 12 [1,6,0,9,0,4,10,0,11,8,0,0,3,2] [] Required := by
  refine priced 9997 [(466,p 0xeba72d439692e520e29062241483c618830c2),(415,p 0xeba62d42d692a4a0e25061e314824418820c2),(155,p 0xeba5ad42d692a4a0e25061e314824418820c2),(52,p 0x7572d6a26420e21061a294824418820c2),(207,p 0x1ac60842018c6)] ?_
  decide +kernel

theorem step15917 : Forces 15 137 12 [1,6,0,9,0,4,10,0,0,8,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628cae520e250622394834518828c2),(1,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15918 : Forces 15 137 12 [1,6,0,9,0,4,10,0,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 11 13 14 ?_
  decide +kernel

theorem step7045 : Forces 15 137 11 [1,6,0,9,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15913⟩, True.intro⟩, step15914⟩, True.intro⟩, True.intro⟩, step15915⟩, step15916⟩, True.intro⟩, step15917⟩, step15918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15919 : Forces 15 137 12 [1,6,0,9,0,4,0,10,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15920 : Forces 15 137 12 [1,6,11,9,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step15921 : Forces 15 137 12 [1,6,0,9,11,4,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step15922 : Forces 15 137 12 [1,6,0,9,0,4,11,10,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step15923 : Forces 15 137 12 [1,6,0,9,0,4,0,10,11,8,0,0,3,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d4396916b41528e626414834618830c2),(4,p 0xeba72d4396916b41528e622414834618830c2),(3,p 0x75d316a16b49324e61e314824418820c2),(4,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step15924 : Forces 15 137 12 [1,6,0,9,0,4,0,10,0,8,11,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0xe9cc58e628b96941528e622394834618830c2),(278,p 0xe9cc58e628b96941528e622394834518828c2),(555,p 0xe9cc58e628b96941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step27743 : Forces 15 137 13 [1,6,0,9,0,4,0,10,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27744 : Forces 15 137 13 [1,6,12,9,0,4,0,10,0,8,0,11,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27745 : Forces 15 137 13 [1,6,0,9,12,4,0,10,0,8,0,11,3,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step27746 : Forces 15 137 13 [1,6,0,9,0,4,12,10,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step34880 : Forces 15 137 14 [1,6,0,9,0,4,0,10,12,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34881 : Forces 15 137 14 [1,6,13,9,0,4,0,10,12,8,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step34882 : Forces 15 137 14 [1,6,0,9,13,4,0,10,12,8,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step40233 : Forces 15 137 16 [1,6,0,9,0,4,13,10,12,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40234 : Forces 15 137 16 [1,6,15,9,0,4,13,10,12,8,0,11,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step40235 : Forces 15 137 16 [1,6,0,9,15,4,13,10,12,8,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step40236 : Forces 15 137 16 [1,6,0,9,0,4,13,10,12,8,15,11,3,2] [] Required := by
  refine collision 5 9 9 14 39 ?_
  decide +kernel

theorem step38295 : Forces 15 137 15 [1,6,0,9,0,4,13,10,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step40233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40234⟩, True.intro⟩, step40235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34883 : Forces 15 137 14 [1,6,0,9,0,4,13,10,12,8,0,11,3,2] [] Required := by
  refine advance 11 13 ?_ step38295
  decide +kernel

theorem step34884 : Forces 15 137 14 [1,6,0,9,0,4,0,10,12,8,13,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step27747 : Forces 15 137 13 [1,6,0,9,0,4,0,10,12,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step34880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34881⟩, True.intro⟩, step34882⟩, True.intro⟩, step34883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27748 : Forces 15 137 13 [1,6,0,9,0,4,0,10,0,8,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15925 : Forces 15 137 12 [1,6,0,9,0,4,0,10,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step27743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27744⟩, True.intro⟩, step27745⟩, True.intro⟩, step27746⟩, True.intro⟩, step27747⟩, True.intro⟩, step27748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7046 : Forces 15 137 11 [1,6,0,9,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15920⟩, True.intro⟩, step15921⟩, True.intro⟩, step15922⟩, True.intro⟩, step15923⟩, True.intro⟩, step15924⟩, step15925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7047 : Forces 15 137 11 [1,6,0,9,0,4,0,0,10,8,0,0,3,2] [] Required := by
  refine priced 10002 [(126,p 0x1d74e5a872d25d528e626414834618830c2),(436,p 0x1d74e5a872d25d528e622394834618830c2),(421,p 0x1d74b5a85ad255324e61e314824418820c2),(169,p 0xe96b593447398314a24318818c2),(56,p 0x1cc6113c739818c6),(56,p 0xc6304210)] ?_
  decide +kernel

theorem step7048 : Forces 15 137 11 [1,6,0,9,0,4,0,0,0,8,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195d524e622394834518828c2),(1,p 0xe9cc59755320e61e314824418820c2)] ?_
  decide +kernel

theorem step7049 : Forces 15 137 11 [1,6,0,9,0,4,0,0,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0xe9cb51d5d528e622414834618830c2),(527,p 0xe98b51555320e61e314824418820c2),(526,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step2898 : Forces 15 137 10 [1,6,0,9,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step7042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7043⟩, True.intro⟩, step7044⟩, True.intro⟩, step7045⟩, step7046⟩, step7047⟩, True.intro⟩, step7048⟩, step7049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2899 : Forces 15 137 10 [1,6,0,0,9,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 98 [(2,p 0x3ae9cb51d65528e614729134618830c2),(1,p 0x3ae9cb51d5d528e612728f34618830c2),(2,p 0x3ae9cb5195d528e612728f34618830c2),(1,p 0x3ae9cb5195d524e610728f34618830c2),(2,p 0x3ae9cb51755324e610728d2c418820c2),(2,p 0x1d5cb5a89a278e73091c318818c2),(2,p 0x74b5ac9a278e73091c318818c2)] ?_
  decide +kernel

end Pure15L137
