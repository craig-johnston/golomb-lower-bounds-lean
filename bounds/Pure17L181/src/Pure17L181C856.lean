import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27911 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step27912 : Forces 17 181 12 [1,3,11,0,0,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step27913 : Forces 17 181 12 [1,3,0,11,0,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10006 [(341,p 0x8506b109cb51931282eaa2414834618830c2),(114,p 0x8506b0f9ab51931282aaa2414834618830c2),(246,p 0x8506b0d98b5192d282a9a231482c518828c2),(57,p 0x8506b0d98b51729282a9a231482c518828c2),(75,p 0x84e6b0c98b51529282689a294824418820c2),(228,p 0x74d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step50899 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step50900 : Forces 17 181 13 [1,3,12,0,11,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step50901 : Forces 17 181 13 [1,3,0,12,11,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step50902 : Forces 17 181 13 [1,3,0,0,11,12,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(275,p 0x42835884e5a8c98941728e612729134618830c2),(111,p 0x42835884e5a8c98941528e612729134618830c2),(110,p 0x42835884e5a8c98941528e612728f34618830c2),(110,p 0x4283587cd5a8c98941528e612728f34618830c2),(152,p 0x4283586cc5a8c96941524e610728d2c518828c2),(41,p 0x4283586cc5a8b94941524e610728d2c518828c2),(330,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step50903 : Forces 17 181 13 [1,3,0,0,11,0,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10006 [(455,p 0x42835884e5a8c98940b49ca92629134618830c2),(50,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(354,p 0x4283586cc5a8c94940a49c890628d2c518828c2),(303,p 0x16b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step50904 : Forces 17 181 13 [1,3,0,0,11,0,0,8,12,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d231682a990628d2c518828c2)] ?_
  decide +kernel

theorem step50905 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 10004 [(155,p 0x42835841ab20d519312832a92629134618830c2),(78,p 0x42835841ab1cd519312832a92628f34618830c2),(387,p 0x42835841ab1cd519312832990628f34618830c2),(78,p 0x42835841ab1ad51931282e990628f34618830c2),(542,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step50906 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step27914 : Forces 17 181 12 [1,3,0,0,11,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50900⟩, step50901⟩, True.intro⟩, step50902⟩, step50903⟩, True.intro⟩, step50904⟩, True.intro⟩, step50905⟩, True.intro⟩, step50906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50907 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50908 : Forces 17 181 13 [1,3,12,0,0,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step50909 : Forces 17 181 13 [1,3,0,12,0,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(296,p 0x42835884e5a8c98941728e622414834618830c2),(230,p 0x42835874d5a8c98941528e622414834618830c2),(132,p 0x42835874d5a8c98941528e622394834518828c2),(230,p 0x42735864c5a8a94941320e61a294824418820c2),(165,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step50910 : Forces 17 181 13 [1,3,0,0,12,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(275,p 0x42835884e5a8c98941728e612729134618830c2),(111,p 0x42835884e5a8c98941528e612729134618830c2),(110,p 0x42835884e5a8c98941528e612728f34618830c2),(110,p 0x4283587cd5a8c98941528e612728f34618830c2),(152,p 0x4283586cc5a8c96941524e610728d2c518828c2),(41,p 0x4283586cc5a8b94941524e610728d2c518828c2),(330,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step70257 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70258 : Forces 17 181 14 [1,3,13,0,0,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step86102 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,9,0,6,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86103 : Forces 17 181 15 [1,3,14,13,0,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step86104 : Forces 17 181 15 [1,3,0,13,14,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86105 : Forces 17 181 15 [1,3,0,13,0,11,12,8,14,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step86106 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,9,14,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step86107 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,9,0,6,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step70259 : Forces 17 181 14 [1,3,0,13,0,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step86102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86103⟩, True.intro⟩, step86104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86105⟩, True.intro⟩, step86106⟩, True.intro⟩, step86107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70260 : Forces 17 181 14 [1,3,0,0,13,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step70261 : Forces 17 181 14 [1,3,0,0,0,11,12,8,13,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70262 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,9,13,6,0,10,5,2] [] Required := by
  refine priced 9999 [(129,p 0x2141ac20d5906a8d98940c49c5a4c4d13c618830c2),(129,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(258,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(129,p 0x2141ac20d58d6a8c98940b49c524c44f34618830c2),(710,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step70263 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step50911 : Forces 17 181 13 [1,3,0,0,0,11,12,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step70257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70258⟩, step70259⟩, step70260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70261⟩, True.intro⟩, step70262⟩, True.intro⟩, step70263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50912 : Forces 17 181 13 [1,3,0,0,0,11,0,8,12,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step50913 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 9997 [(69,p 0x42835841ab20d51b31283259cc4d134618830c2),(219,p 0x42835841ab1ed51931282e51cc4cf34618830c2),(82,p 0x42835841ab1ed51931282e51cc44f34618830c2),(288,p 0x42835841ab1ad51931282e51cc44f34618830c2),(69,p 0xe9ad61525282241cc34b24418820c2),(110,p 0xd9ad61525282241cc34b24418820c2),(68,p 0xd9ad61525282241cc34924418820c2),(206,p 0x25292239cc3491c318818c2)] ?_
  decide +kernel

theorem step50914 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27915 : Forces 17 181 12 [1,3,0,0,0,11,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50908⟩, step50909⟩, step50910⟩, True.intro⟩, step50911⟩, True.intro⟩, step50912⟩, True.intro⟩, step50913⟩, True.intro⟩, step50914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50915 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step50916 : Forces 17 181 13 [1,3,12,0,0,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step50917 : Forces 17 181 13 [1,3,0,12,0,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 303 [(12,p 0x42835884e5a8c98940b49caa2414834618830c2),(6,p 0x4283586cc5a8c96940a49c9a239482c518828c2),(5,p 0x4283586cc5a8c94940a49c9a231482c518828c2),(2,p 0x42735864c5a8a94940949c89a294824418820c2),(8,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step70264 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step70265 : Forces 17 181 14 [1,3,13,0,12,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step70266 : Forces 17 181 14 [1,3,0,13,12,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step70267 : Forces 17 181 14 [1,3,0,0,12,13,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step70268 : Forces 17 181 14 [1,3,0,0,12,0,11,8,13,9,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0a90628d2c518828c2)] ?_
  decide +kernel

theorem step70269 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,9,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70270 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,9,0,6,13,10,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step50918 : Forces 17 181 13 [1,3,0,0,12,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step70264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70265⟩, step70266⟩, True.intro⟩, step70267⟩, True.intro⟩, True.intro⟩, step70268⟩, True.intro⟩, step70269⟩, True.intro⟩, step70270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70271 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,9,0,6,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70272 : Forces 17 181 14 [1,3,13,0,0,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step86108 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,9,0,6,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86109 : Forces 17 181 15 [1,3,14,13,0,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step86110 : Forces 17 181 15 [1,3,0,13,14,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x8506b10a0b51b312818938b4984a4a3c718838c2),(41,p 0x8506b109cb519312816938a4984a4a34618830c2),(16,p 0x42835884e5a8c98940b49c524c34618830c2),(106,p 0x42835884e5a8c98940a49c524c34618830c2),(58,p 0x42835884d5a8c98940a49c524c34618830c2),(90,p 0x4283587cd5a8c98940a49c524c34618830c2),(16,p 0x4283587cd5a8c98940a49c524c34518828c2),(344,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(24,p 0x4283586cc5a8c94940a49c4a4c2c418820c2),(115,p 0xd9ad6192d6a2a4a5024318818c2),(24,p 0x1ad68c5ac525224318818c2),(33,p 0x1ad68c5ac52521c318818c2),(25,p 0xc5ac4a521c318818c2),(90,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step86111 : Forces 17 181 15 [1,3,0,13,0,12,11,8,14,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step86112 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,9,14,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step86113 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,9,0,6,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step70273 : Forces 17 181 14 [1,3,0,13,0,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step86108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86109⟩, True.intro⟩, step86110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86111⟩, True.intro⟩, step86112⟩, True.intro⟩, step86113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70274 : Forces 17 181 14 [1,3,0,0,13,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2)] ?_
  decide +kernel

theorem step70275 : Forces 17 181 14 [1,3,0,0,0,12,11,8,13,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(674,p 0x8506b0d98b50c5a462d044f2c518828c2),(225,p 0x8506b0d98b50c5a45ad044d2c418820c2),(225,p 0x427b5864c5a862d23cd24418820c2),(224,p 0x35ad325ad43491c318818c2),(113,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step70276 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,9,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70277 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step50919 : Forces 17 181 13 [1,3,0,0,0,12,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step70271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70272⟩, step70273⟩, step70274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70275⟩, True.intro⟩, step70276⟩, True.intro⟩, step70277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50920 : Forces 17 181 13 [1,3,0,0,0,0,11,8,12,9,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step50921 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 10006 [(417,p 0x42835841ab20d51b31281893974d13c718838c2),(119,p 0x42835841ab20d51b312818939544f2c518828c2),(893,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step50922 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step27916 : Forces 17 181 12 [1,3,0,0,0,0,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step50915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50916⟩, step50917⟩, step50918⟩, step50919⟩, True.intro⟩, True.intro⟩, step50920⟩, True.intro⟩, step50921⟩, True.intro⟩, step50922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27917 : Forces 17 181 12 [1,3,0,0,0,0,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(325,p 0x8506b109ab50c5a462d05d54cf34618830c2),(65,p 0x8506b0d98b50c5a462d055544f34518828c2),(86,p 0x8506b0d98b50c5a462d055344d2c518828c2),(347,p 0x8506b0d98b50c5a462d05533cd2c518828c2),(64,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(22,p 0x4283586cc5a85ad25533cb24418820c2),(65,p 0x42835864c5a85ad25533cb24418820c2),(152,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step27918 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 10 12 13 16 17 ?_
  decide +kernel

theorem step27919 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 11 13 13 16 17 ?_
  decide +kernel

theorem step11212 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step27911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27912⟩, step27913⟩, step27914⟩, step27915⟩, step27916⟩, True.intro⟩, step27917⟩, True.intro⟩, step27918⟩, True.intro⟩, step27919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3857 : Forces 17 181 10 [1,3,0,0,0,0,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(10,p 0x430a0d6106ad0b662506554d134618830c2),(101,p 0x430a0d6106acdb262505d54d134618830c2),(269,p 0x430a0d6106acdb262505d54cf34618830c2),(120,p 0x430a0d6106acdb262505d544f34618830c2),(81,p 0x430a0d6106acdb25a505d544f34618830c2),(111,p 0x430a0d6106acdb25a505d344f34518828c2),(31,p 0x4309cd60d6accae52504d134b24418820c2),(79,p 0x42f9ad60d6accaa4a504d134b24418820c2),(53,p 0x84d6b4ca64a5044f2cb24418820c2),(298,p 0x2135ad2e4a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step3858 : Forces 17 181 10 [1,3,0,0,0,0,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10002 [(10,p 0x42839a41cc430b66a506d74d134618830c2),(202,p 0x42839a41cc42db262505d54cf34618830c2),(9,p 0x42839a41cc42db262505d544f34618830c2),(581,p 0x42839a41cc3adb25a5055344f34518828c2),(39,p 0x42839a41cc36db25a505533cb24418820c2),(94,p 0x42839a41cc36caa52504d13c924418820c2),(39,p 0x42839a3dcc36caa52504d134924418820c2),(216,p 0xf18c60e18c4)] ?_
  decide +kernel

end Pure17L181
