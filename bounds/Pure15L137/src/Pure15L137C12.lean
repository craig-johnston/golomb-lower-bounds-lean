import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3420 : Forces 15 137 11 [1,3,0,0,0,5,0,7,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step8040 : Forces 15 137 12 [1,3,10,0,0,5,0,7,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step8041 : Forces 15 137 12 [1,3,10,11,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 10002 [(189,p 0xebae98a48b520a9473111ca40c51862883142),(63,p 0xebae98a48b520992730f18a40c51862883142),(190,p 0xebac96a48b520992730f18a40c51862883142),(662,p 0x1d7572d4914a41320e61e3148),(726,p 0x3abaa5292447398314a),(1009,p 0x2e5294)] ?_
  decide +kernel

theorem step8042 : Forces 15 137 12 [1,3,10,0,11,5,0,7,9,0,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8043 : Forces 15 137 12 [1,3,10,0,0,5,11,7,9,0,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step8044 : Forces 15 137 12 [1,3,10,0,0,5,0,7,9,11,0,0,6,2] [] Required := by
  refine priced 10002 [(531,p 0xeba72d4396918b41528e62678c41862083102),(49,p 0xeba72d4316916b41528e62678c41862083102),(434,p 0x7592d6a16b49320e61a58841842082102),(290,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step17059 : Forces 15 137 13 [1,3,10,0,0,5,0,7,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step17060 : Forces 15 137 13 [1,3,10,12,0,5,0,7,9,0,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x74e62cb96a48b520992730f18a40c51852882942),(3,p 0xe9cc5972d4914a41320e61e3148),(3,p 0xe98c5972d4914a41320e61a3148),(4,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step17061 : Forces 15 137 13 [1,3,10,0,12,5,0,7,9,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a50739c2108)] ?_
  decide +kernel

theorem step17062 : Forces 15 137 13 [1,3,10,0,0,5,12,7,9,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step17063 : Forces 15 137 13 [1,3,10,0,0,5,0,7,9,12,11,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x74e62c731439891cc41728e62678c41862083102),(87,p 0x3a7316398a18c49528e62678c41862083102),(527,p 0xe9cc59324e61e68a41842082102),(44,p 0x18c6111ce61a2108)] ?_
  decide +kernel

theorem step17064 : Forces 15 137 13 [1,3,10,0,0,5,0,7,9,0,11,12,6,2] [] Required := by
  refine priced 9999 [(345,p 0x192d4916a41320e61e68841842082102),(689,p 0x172d4914a41320e61e68841842082102),(345,p 0x172d4914a41320e61a68841842082102),(690,p 0xa94a4911ce61a2108),(1034,p 0x294a1a2108)] ?_
  decide +kernel

theorem step8045 : Forces 15 137 12 [1,3,10,0,0,5,0,7,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17060⟩, step17061⟩, True.intro⟩, step17062⟩, True.intro⟩, True.intro⟩, step17063⟩, True.intro⟩, step17064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8046 : Forces 15 137 12 [1,3,10,0,0,5,0,7,9,0,0,11,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d4914a41320e61e68841842082102),(476,p 0x2ea94a4911ce61a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step3421 : Forces 15 137 11 [1,3,10,0,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8041⟩, step8042⟩, True.intro⟩, step8043⟩, True.intro⟩, True.intro⟩, step8044⟩, step8045⟩, step8046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3422 : Forces 15 137 11 [1,3,0,10,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x1d75d394918a41528e626414834618830c2),(3,p 0x1d7572d4914a41320e61e314824418820c2),(1,p 0x1d657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step3423 : Forces 15 137 11 [1,3,0,0,10,5,0,7,9,0,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1d75d394918a41528e612728f34618830c2),(1,p 0x1d75d314916a41528e612728f34618830c2),(1,p 0x1d7572d4914a41324e610728d24418820c2),(1,p 0x759294a0e73891c318818c2)] ?_
  decide +kernel

theorem step3424 : Forces 15 137 11 [1,3,0,0,0,5,10,7,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(326,p 0x1d75d394918a40a51c528c4cf34618830c2),(109,p 0x1d75d354916a40a51c528c4cf34618830c2),(108,p 0x75d5cb52452903cd34418820c2),(544,p 0x75d5cb52452903cd24418820c2),(217,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step3425 : Forces 15 137 11 [1,3,0,0,0,5,0,7,9,10,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8047 : Forces 15 137 12 [1,3,0,0,0,5,0,7,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step17065 : Forces 15 137 13 [1,3,11,0,0,5,0,7,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step17066 : Forces 15 137 13 [1,3,11,12,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x74e62cb96a48b520992730f18a40c51852882942),(3,p 0xe9cc5972d4914a41320e61e3148),(3,p 0xe98c5972d4914a41320e61a3148),(4,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step28575 : Forces 15 137 14 [1,3,11,0,12,5,0,7,9,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step28576 : Forces 15 137 14 [1,3,11,13,12,5,0,7,9,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step28577 : Forces 15 137 14 [1,3,11,0,12,5,13,7,9,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step28578 : Forces 15 137 14 [1,3,11,0,12,5,0,7,9,13,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b1cc50e624b94730939478c41862083102),(1,p 0xe9cc58d628992730739468a41842082102)] ?_
  decide +kernel

theorem step28579 : Forces 15 137 14 [1,3,11,0,12,5,0,7,9,0,10,13,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step17067 : Forces 15 137 13 [1,3,11,0,12,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step28575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28576⟩, True.intro⟩, True.intro⟩, step28577⟩, True.intro⟩, True.intro⟩, step28578⟩, True.intro⟩, step28579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17068 : Forces 15 137 13 [1,3,11,0,0,5,12,7,9,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step17069 : Forces 15 137 13 [1,3,11,0,0,5,0,7,9,12,10,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x74e62c731439891cc41728e62678c41862083102),(87,p 0x3a7316398a18c49528e62678c41862083102),(527,p 0xe9cc59324e61e68a41842082102),(44,p 0x18c6111ce61a2108)] ?_
  decide +kernel

theorem step17070 : Forces 15 137 13 [1,3,11,0,0,5,0,7,9,0,10,12,6,2] [] Required := by
  refine priced 9999 [(345,p 0x192d4916a41320e61e68841842082102),(689,p 0x172d4914a41320e61e68841842082102),(345,p 0x172d4914a41320e61a68841842082102),(690,p 0xa94a4911ce61a2108),(1034,p 0x294a1a2108)] ?_
  decide +kernel

theorem step8048 : Forces 15 137 12 [1,3,11,0,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17066⟩, step17067⟩, True.intro⟩, step17068⟩, True.intro⟩, True.intro⟩, step17069⟩, True.intro⟩, step17070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8049 : Forces 15 137 12 [1,3,0,11,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine priced 10002 [(128,p 0xe9cc59d394918a4172ce626414834618830c2),(128,p 0xe9cc59d394918a41528e622394834618830c2),(129,p 0xe9cc59d314916a41524e622394834618830c2),(897,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step8050 : Forces 15 137 12 [1,3,0,0,11,5,0,7,9,0,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step8051 : Forces 15 137 12 [1,3,0,0,0,5,11,7,9,0,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step8052 : Forces 15 137 12 [1,3,0,0,0,5,0,7,9,11,10,0,6,2] [] Required := by
  refine priced 10001 [(120,p 0xe9cc58e628731239882e59cc5513c618830c2),(299,p 0xe9cc58e628731239882e51cc4cf34618830c2),(120,p 0x74e62c731431892e51cc4cf34618830c2),(419,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step8053 : Forces 15 137 12 [1,3,0,0,0,5,0,7,9,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x325a9229482641cc3cd24418820c2)] ?_
  decide +kernel

theorem step3426 : Forces 15 137 11 [1,3,0,0,0,5,0,7,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8048⟩, step8049⟩, step8050⟩, True.intro⟩, step8051⟩, True.intro⟩, True.intro⟩, step8052⟩, True.intro⟩, step8053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3427 : Forces 15 137 11 [1,3,0,0,0,5,0,7,9,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step1829 : Forces 15 137 10 [1,3,0,0,0,5,0,7,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3421⟩, step3422⟩, step3423⟩, True.intro⟩, step3424⟩, True.intro⟩, True.intro⟩, step3425⟩, step3426⟩, step3427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3428 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8054 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step8055 : Forces 15 137 12 [1,3,10,11,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0xeba72d464b4a0a9473111ca40c51862883142),(208,p 0x3ae9cb51729282641cc3c62902946),(313,p 0x7572d6a2a5250447398294a),(312,p 0x1d5cb5a85252447398294a)] ?_
  decide +kernel

theorem step8056 : Forces 15 137 12 [1,3,10,0,11,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d464b4a0a92730839478c41862083102),(370,p 0x1d2d6b2a4a504473982108),(1482,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step8057 : Forces 15 137 12 [1,3,10,0,0,5,11,7,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step8058 : Forces 15 137 12 [1,3,10,0,0,5,0,7,11,9,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0xeba72d4316916b41528e62268c41862083102),(333,p 0x3ac96b51120e61a48841842082102),(667,p 0x3ab96b5111ce61a2108),(333,p 0x5ad6)] ?_
  decide +kernel

theorem step17071 : Forces 15 137 13 [1,3,10,0,0,5,0,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step17072 : Forces 15 137 13 [1,3,10,12,0,5,0,7,0,9,11,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62c731464b4a0a9473111ca40c51862883142),(277,p 0xe9cc58c628b94941120e61a3148),(834,p 0x398c2a4a50447398314a)] ?_
  decide +kernel

theorem step17073 : Forces 15 137 13 [1,3,10,0,12,5,0,7,0,9,11,0,6,2] [] Required := by
  refine priced 10001 [(286,p 0x74e62c731464b4a0a94730839478c41862083102),(571,p 0x74e62c73145cb4a0a92730839468c41852082902),(572,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step17074 : Forces 15 137 13 [1,3,10,0,0,5,12,7,0,9,11,0,6,2] [] Required := by
  refine priced 10000 [(408,p 0x74e62c731464b4a05a4e29262278c41862083102),(204,p 0x74e62c73145cb4a0524e29262278c41862083102),(1021,p 0x3a63165494a06922106)] ?_
  decide +kernel

theorem step17075 : Forces 15 137 13 [1,3,10,0,0,5,0,7,12,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49528e62268c41852082902)] ?_
  decide +kernel

theorem step17076 : Forces 15 137 13 [1,3,10,0,0,5,0,7,0,9,11,12,6,2] [] Required := by
  refine collision 9 11 11 14 20 ?_
  decide +kernel

theorem step8059 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step17071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17072⟩, step17073⟩, True.intro⟩, step17074⟩, True.intro⟩, step17075⟩, True.intro⟩, True.intro⟩, step17076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8060 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,9,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb5a8a94941120e61a58841842082102),(1,p 0x192d6a2a4a504473986922106),(2,p 0xb5ac4a521ce71a2108)] ?_
  decide +kernel

theorem step3429 : Forces 15 137 11 [1,3,10,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8055⟩, step8056⟩, True.intro⟩, step8057⟩, True.intro⟩, step8058⟩, True.intro⟩, step8059⟩, step8060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8061 : Forces 15 137 12 [1,3,0,10,0,5,0,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8062 : Forces 15 137 12 [1,3,11,10,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(336,p 0xeba72d45cb4a0a94731120a40c51862883142),(84,p 0x1d64b5a8a94941320e61a2948),(504,p 0x1d64b5a8a94941120e61a2948),(673,p 0x1d64b5a8a9494111ce61a2948),(420,p 0x1d64b5a8a9294111ce61a2948),(84,p 0x1d5cb5a8a9294111ce61a2948)] ?_
  decide +kernel

theorem step8063 : Forces 15 137 12 [1,3,0,10,11,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(163,p 0xeba72d464b4a0a94730839439c834618830c2),(598,p 0xeba72d464b4a0a94730839439c834518828c2),(109,p 0x75d396a2e525054839839ca2c418820c2),(217,p 0x3ac96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step8064 : Forces 15 137 12 [1,3,0,10,0,5,11,7,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(328,p 0xeba72d464b4a0524e292622414834618830c2),(164,p 0xeba72d45cb4a0524e29262239482c418820c2),(328,p 0xeba62d45ca4a0524e252622314824418820c2),(328,p 0x75d316a2a525025271e314824418820c2),(163,p 0x3ac96b51525281a294824418820c2)] ?_
  decide +kernel

theorem step8065 : Forces 15 137 12 [1,3,0,10,0,5,0,7,11,9,0,0,6,2] [] Required := by
  refine priced 9997 [(444,p 0xeba72d4396918b41728e626414834618830c2),(223,p 0x75d316a16b49324e61e314824418820c2),(555,p 0x3ac96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step8066 : Forces 15 137 12 [1,3,0,10,0,5,0,7,0,9,11,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e628c96941528e622394834618830c2),(555,p 0xe9cc58c628b94941324e61e314824418820c2)] ?_
  decide +kernel

theorem step17077 : Forces 15 137 13 [1,3,0,10,0,5,0,7,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17078 : Forces 15 137 13 [1,3,12,10,0,5,0,7,0,9,0,11,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17079 : Forces 15 137 13 [1,3,0,10,12,5,0,7,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step17080 : Forces 15 137 13 [1,3,0,10,0,5,12,7,0,9,0,11,6,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step17081 : Forces 15 137 13 [1,3,0,10,0,5,0,7,12,9,0,11,6,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step17082 : Forces 15 137 13 [1,3,0,10,0,5,0,7,0,9,12,11,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8067 : Forces 15 137 12 [1,3,0,10,0,5,0,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step17077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17078⟩, True.intro⟩, step17079⟩, True.intro⟩, step17080⟩, True.intro⟩, step17081⟩, True.intro⟩, step17082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3430 : Forces 15 137 11 [1,3,0,10,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8062⟩, True.intro⟩, step8063⟩, True.intro⟩, step8064⟩, True.intro⟩, step8065⟩, True.intro⟩, step8066⟩, step8067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3431 : Forces 15 137 11 [1,3,0,0,10,5,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(91,p 0x1d74e5a8e98941528e612729134618830c2),(500,p 0x1d74e5a8c96941528e612728f34618830c2),(45,p 0x1d74e5a8c96941524e610728f34618830c2),(182,p 0x1d74e5a8b94941320e610728d2c418820c2),(364,p 0xeb25ad45494a088e73091c318818c2)] ?_
  decide +kernel

theorem step3432 : Forces 15 137 11 [1,3,0,0,0,5,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(105,p 0x1d74e5a8c96940a49c524c4d134618830c2),(211,p 0x1d74e5a8b96940a49c524c44f34518828c2),(842,p 0x1d74c5a8b94940949c4a4c44d24418820c2),(210,p 0x7592d6a2a4a503cb24418820c2),(106,p 0x1d5cb5a84a523491c318818c2)] ?_
  decide +kernel

theorem step3433 : Forces 15 137 11 [1,3,0,0,0,5,0,7,10,9,0,0,6,2] [] Required := by
  refine priced 10006 [(93,p 0x1d74e5a872d231682e51cc4d134618830c2),(463,p 0x1d74e5a872d231682a51cc4cf34618830c2),(185,p 0xeba5ad42d692a49cc3cd24418820c2),(278,p 0x7592d6a2241cc34b24418820c2),(185,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step3434 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step8068 : Forces 15 137 12 [1,3,0,0,0,5,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step17083 : Forces 15 137 13 [1,3,11,0,0,5,0,7,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step17084 : Forces 15 137 13 [1,3,11,12,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step17085 : Forces 15 137 13 [1,3,11,0,12,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(645,p 0x3a72d464b4a0a92730839468c41862083102),(323,p 0x2d6b2a4a503c73982108),(1613,p 0xb5ac4a523c73982108),(322,p 0x2d6b12948739c2108),(645,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step17086 : Forces 15 137 13 [1,3,11,0,0,5,12,7,0,9,0,10,6,2] [] Required := by
  refine priced 9998 [(588,p 0x3a72d45cb4a0524e25262268c41852082902),(588,p 0xe96b51529281a58841842082102),(1177,p 0x16b59325281a2108)] ?_
  decide +kernel

theorem step17087 : Forces 15 137 13 [1,3,11,0,0,5,0,7,12,9,0,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d316a16b49120e61a58841842082102),(715,p 0xc96b5111ce61a58841842082102),(1071,p 0x16b5911ce61a2108),(1786,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step17088 : Forces 15 137 13 [1,3,11,0,0,5,0,7,0,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step8069 : Forces 15 137 12 [1,3,11,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17084⟩, step17085⟩, True.intro⟩, step17086⟩, True.intro⟩, step17087⟩, True.intro⟩, step17088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17089 : Forces 15 137 13 [1,3,0,11,0,5,0,7,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17090 : Forces 15 137 13 [1,3,12,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17091 : Forces 15 137 13 [1,3,0,11,12,5,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step17092 : Forces 15 137 13 [1,3,0,11,0,5,12,7,0,9,0,10,6,2] [] Required := by
  refine priced 10005 [(199,p 0x3a72d464b4a0524e292626414834618830c2),(66,p 0x3a72d45cb4a0524e292622394834518828c2),(132,p 0x3a72d45cb4a0524e252622394834518828c2),(67,p 0x3a72d45cb4a0524e25262239482c418820c2),(861,p 0x3a62d454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step17093 : Forces 15 137 13 [1,3,0,11,0,5,0,7,12,9,0,10,6,2] [] Required := by
  refine priced 9997 [(444,p 0x3a72d4396918b41528e626414834618830c2),(223,p 0x1d316a16b49324e61e314824418820c2),(444,p 0xd96b51320e61a314824418820c2),(111,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step17094 : Forces 15 137 13 [1,3,0,11,0,5,0,7,0,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8070 : Forces 15 137 12 [1,3,0,11,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step17089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17090⟩, True.intro⟩, step17091⟩, True.intro⟩, step17092⟩, True.intro⟩, step17093⟩, True.intro⟩, step17094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8071 : Forces 15 137 12 [1,3,0,0,11,5,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step8072 : Forces 15 137 12 [1,3,0,0,0,5,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step8073 : Forces 15 137 12 [1,3,0,0,0,5,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step8074 : Forces 15 137 12 [1,3,0,0,0,5,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3435 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step8068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8069⟩, step8070⟩, step8071⟩, True.intro⟩, step8072⟩, True.intro⟩, step8073⟩, True.intro⟩, step8074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1830 : Forces 15 137 10 [1,3,0,0,0,5,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3429⟩, step3430⟩, step3431⟩, True.intro⟩, step3432⟩, True.intro⟩, step3433⟩, True.intro⟩, step3434⟩, step3435⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
