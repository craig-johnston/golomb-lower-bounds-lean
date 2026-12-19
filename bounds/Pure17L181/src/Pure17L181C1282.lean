import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30920 : Forces 17 181 12 [1,6,0,0,0,9,0,10,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step56285 : Forces 17 181 13 [1,6,11,0,0,9,0,10,0,4,0,8,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56286 : Forces 17 181 13 [1,6,11,12,0,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0x86141ac4282d46cc4a0b94731120a40e51862883142),(378,p 0x86141ac3a6ad464c4a0a9473111ca40c51862883142),(168,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(631,p 0x10be6b5864c5a8a94941120e61a2948),(42,p 0x426b5a64b5a85252447398314a)] ?_
  decide +kernel

theorem step56287 : Forces 17 181 13 [1,6,11,0,12,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4282d46cc4a0c96730a39489041872083902),(1,p 0x86141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x86141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step56288 : Forces 17 181 13 [1,6,11,0,0,9,12,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x86141ac4282d46cc4a0624e2d262a88e41872083902),(257,p 0x86141ac366ad464b4a0524e29262268c41852082902),(598,p 0x2184d6b0c98b51529281e58841842082102),(86,p 0x2135ad2e5ad429291a2108)] ?_
  decide +kernel

theorem step56289 : Forces 17 181 13 [1,6,11,0,0,9,0,10,12,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad4316916b41528e62268c41852082902),(477,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step56290 : Forces 17 181 13 [1,6,11,0,0,9,0,10,0,4,12,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x2135ad1294911ce6162108)] ?_
  decide +kernel

theorem step56291 : Forces 17 181 13 [1,6,11,0,0,9,0,10,0,4,0,8,12,0,3,2] [] Required := by
  refine priced 100 [(1,p 0x85073483988505a8d9a94192ce62a88e41872083902),(4,p 0x850734839874d5a8c96941524e62278c41852082902),(2,p 0x85073483986cd5a8c96941524e62268a41852082902),(3,p 0x85073483986cd5a8b94941520e61e68a41842082102)] ?_
  decide +kernel

theorem step56292 : Forces 17 181 13 [1,6,11,0,0,9,0,10,0,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step30921 : Forces 17 181 12 [1,6,11,0,0,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step56285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56286⟩, step56287⟩, True.intro⟩, step56288⟩, True.intro⟩, step56289⟩, True.intro⟩, step56290⟩, True.intro⟩, step56291⟩, step56292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30922 : Forces 17 181 12 [1,6,0,11,0,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(59,p 0x10c2835884f5a8c98941728e62241483c618830c2),(137,p 0x10c2835884f5a8c98941728e622414834618830c2),(58,p 0x10c2835874d5a8c98941728e622414834618830c2),(196,p 0x10c2835874d5a8c98941528e622394834518828c2),(39,p 0x10c283586cd5a8c98941528e622394834518828c2),(255,p 0x10c283586cd5a8c96941524e622394834518828c2),(332,p 0x10be6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step30923 : Forces 17 181 12 [1,6,0,0,11,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10c283588505a8c98941728e61472913c618830c2),(384,p 0x10c283586cd5a8c96941524e610728f34518828c2),(769,p 0xe73818c6)] ?_
  decide +kernel

theorem step30924 : Forces 17 181 12 [1,6,0,0,0,9,11,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 4999 [(169,p 0x10c283588505a8d98940c49c5a4c55144718838c2),(19,p 0x10c283586cd5a8c96940a49c524c44d2c418820c2),(19,p 0x10c2835864c5a8b94940a49c4a4c44d2c418820c2),(94,p 0x86139ac3262d454a4a04a4e3cb24418820c2),(150,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(94,p 0x4309ad619316a2a52503cb24418820c2)] ?_
  decide +kernel

theorem step30925 : Forces 17 181 12 [1,6,0,0,0,9,0,10,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(162,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(65,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(130,p 0x10c283586cd5a862d231682a51cc44d34518828c2),(421,p 0x10c283586cd5a862d231682a51cc3cd34518828c2),(65,p 0x10c283586cc5a862d231682a51cc3cd34518828c2),(129,p 0x86141ac3262d42d692a51cc3cd24418820c2),(114,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30926 : Forces 17 181 12 [1,6,0,0,0,9,0,10,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10002 [(227,p 0x10c2835841ab20d51b31283259cc4d13c618830c2),(228,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(227,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(227,p 0x426b5a29292239cc3491c318818c2),(455,p 0x39ce1218c6)] ?_
  decide +kernel

theorem step30927 : Forces 17 181 12 [1,6,0,0,0,9,0,10,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(231,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(19,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(501,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(20,p 0x10a0e690730d9ab51729282a49cc44d24418820c2),(135,p 0x10a0e690730d9ab51729282641cc3cb24418820c2),(19,p 0x10a0e690730c98b51729282641cc3cb24418820c2),(77,p 0x850734c98b51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step56293 : Forces 17 181 13 [1,6,0,0,0,9,0,10,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73500 : Forces 17 181 14 [1,6,12,0,0,9,0,10,0,4,0,8,0,11,3,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73501 : Forces 17 181 14 [1,6,12,13,0,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step73502 : Forces 17 181 14 [1,6,12,0,13,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10004 [(101,p 0x2141ac4282d46cc4a0b94730a39488e41862083102),(152,p 0x2141ac427ad464c4a0b94730a39488e41862083102),(101,p 0x2141ac427ad464c4a0b94730a39488c41862083102),(75,p 0x2141ac3a6ad464c4a0a94730839488c41862083102),(127,p 0x2141ac3a6ad464b4a0a94730839478c41852082902),(25,p 0x2141ac366ad464b4a0a94730839478c41852082902),(50,p 0x2141ac366ad464b4a0a92730839478c41852082902),(152,p 0x2141ac366ad464b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step117441 : Forces 17 181 16 [1,6,12,0,0,9,13,10,0,4,0,8,0,11,3,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step117442 : Forces 17 181 16 [1,6,12,15,0,9,13,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 9997 [(53,p 0x10a0d621416a366250312716931520a41051872883942),(214,p 0x10a0d6213d6a3262502d2714931120a40e51862883142),(375,p 0x10a0d61b356a325a5029271493111ca40c51852882942),(534,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step117443 : Forces 17 181 16 [1,6,12,0,15,9,13,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10001 [(385,p 0x10a0d621416a3262502d2714930a49488e41862083102),(384,p 0x8506b0d9ab5192d2814938a49878c41852082902)] ?_
  decide +kernel

theorem step117444 : Forces 17 181 16 [1,6,12,0,0,9,13,10,15,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117445 : Forces 17 181 16 [1,6,12,0,0,9,13,10,0,4,15,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step117446 : Forces 17 181 16 [1,6,12,0,0,9,13,10,0,4,0,8,15,11,3,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step92911 : Forces 17 181 15 [1,6,12,0,0,9,13,10,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step117441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117442⟩, step117443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117444⟩, True.intro⟩, step117445⟩, True.intro⟩, step117446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73503 : Forces 17 181 14 [1,6,12,0,0,9,13,10,0,4,0,8,0,11,3,2] [] Required := by
  refine advance 13 15 ?_ step92911
  decide +kernel

theorem step73504 : Forces 17 181 14 [1,6,12,0,0,9,0,10,13,4,0,8,0,11,3,2] [] Required := by
  refine priced 5000 [(184,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(184,p 0x2141ac366ad4316916b41528e62268c41852082902),(92,p 0x2141ac3662d4316916b41524e61e68a41842082102),(31,p 0x84d6b0c98b51120e61a58841842082102),(153,p 0xd6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step73505 : Forces 17 181 14 [1,6,12,0,0,9,0,10,0,4,13,8,0,11,3,2] [] Required := by
  refine priced 10003 [(363,p 0x2141ac20d5906a8c9894172ce62688e41862083102),(259,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(155,p 0x84d6b0b94941120e61a58841842082102),(52,p 0x35ad2a4a504483986922106)] ?_
  decide +kernel

theorem step73506 : Forces 17 181 14 [1,6,12,0,0,9,0,10,0,4,0,8,13,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step56294 : Forces 17 181 13 [1,6,12,0,0,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step73500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73501⟩, step73502⟩, True.intro⟩, step73503⟩, True.intro⟩, step73504⟩, True.intro⟩, step73505⟩, True.intro⟩, step73506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56295 : Forces 17 181 13 [1,6,0,12,0,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10003 [(175,p 0x4283588505a8c98941728e62641483c618830c2),(176,p 0x42835884d5a8c98941728e622394834618830c2),(351,p 0x4283586cd5a8c96941528e622394834518828c2),(263,p 0x426b5864c5a8a94941120e61a294824418820c2),(88,p 0x6b5a64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step56296 : Forces 17 181 13 [1,6,0,0,12,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56297 : Forces 17 181 13 [1,6,0,0,0,9,12,10,0,4,0,8,0,11,3,2] [] Required := by
  refine priced 10000 [(263,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(53,p 0x4283588505a8c98940b49c524c4513c618830c2),(263,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(210,p 0x2139ac3262d454a4a04a4e3cb24418820c2),(158,p 0x109ad619316a2a525034b24418820c2)] ?_
  decide +kernel

theorem step56298 : Forces 17 181 13 [1,6,0,0,0,9,0,10,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 8 10 13 16 16 ?_
  decide +kernel

theorem step56299 : Forces 17 181 13 [1,6,0,0,0,9,0,10,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 9 11 13 16 16 ?_
  decide +kernel

theorem step56300 : Forces 17 181 13 [1,6,0,0,0,9,0,10,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30928 : Forces 17 181 12 [1,6,0,0,0,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step56293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56294⟩, step56295⟩, step56296⟩, True.intro⟩, step56297⟩, True.intro⟩, step56298⟩, True.intro⟩, step56299⟩, True.intro⟩, step56300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13589 : Forces 17 181 11 [1,6,0,0,0,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step30920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30921⟩, step30922⟩, step30923⟩, True.intro⟩, step30924⟩, True.intro⟩, step30925⟩, True.intro⟩, step30926⟩, True.intro⟩, step30927⟩, step30928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13590 : Forces 17 181 11 [1,6,0,0,0,9,0,0,10,4,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(168,p 0x218506b10a0b50d5a4cae51cc44f34618830c2),(672,p 0x218506b0d9ab50c5a4baa51cc44f34518828c2),(168,p 0x426b5a64b5a889e39cc2c91c318818c2),(168,p 0x109ad6972d6a2239ce2c91c318818c2),(85,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13591 : Forces 17 181 11 [1,6,0,0,0,9,0,0,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x218506b0835641aa36cb259cc4d13c618830c2),(222,p 0x218506b0835635aa32cae51cc44f34618830c2),(223,p 0x218506b0835635aa32bae51cc44f34618830c2),(222,p 0x2135ad2a8a239cc3491c318818c2),(222,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13592 : Forces 17 181 11 [1,6,0,0,0,9,0,0,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 9999 [(30,p 0x2141cd20e621416a36db259cc5513c618830c2),(25,p 0x2141cd20e621416a36cae51cc54f34518828c2),(100,p 0x2141cd20e61d356a32baa51cc44f34518828c2),(677,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(56,p 0x2141cd20e61b356a32aaa49cc44b24418820c2),(45,p 0x2141cd20e61b356a2eaaa49cc44b24418820c2),(55,p 0x2141cd20e61b356a2eaa241cc34924418820c2)] ?_
  decide +kernel

theorem step30929 : Forces 17 181 12 [1,6,0,0,0,9,0,0,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step56301 : Forces 17 181 13 [1,6,11,0,0,9,0,0,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e62678c41862083102),(4,p 0x8506b109ab5195d728e62278c41862083102),(12,p 0x8506b0e9ab5195d524e62278c41852082902),(8,p 0x84d6b0c98b51755320e61e58841842082102),(4,p 0xd6b4c96b5154511ce61a2108),(2,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step56302 : Forces 17 181 13 [1,6,11,12,0,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9999 [(141,p 0x42835884e5a8cb2a9473111ca40e51862883142),(422,p 0x42835874d5a8caea9473111ca40c51862883142),(564,p 0x84d6b0c98b51555120e61a2948),(141,p 0x35ad325ad4551447398314a),(422,p 0x35ad2e5ad45513c7398294a),(141,p 0xb96b51544739c294a)] ?_
  decide +kernel

theorem step56303 : Forces 17 181 13 [1,6,11,0,12,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9998 [(294,p 0x42835874d5a8caea92730839478c41862083102),(588,p 0x42835864c5a8baa890730739468a41842082102),(2059,p 0x35ad2e5ad45513c73982108)] ?_
  decide +kernel

theorem step56304 : Forces 17 181 13 [1,6,11,0,0,9,12,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x42735864c5a8aaa420e21061e58841842082102),(1428,p 0xd6b4b96b51521081a2108),(1429,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step92912 : Forces 17 181 15 [1,6,11,0,0,9,0,12,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92913 : Forces 17 181 15 [1,6,11,14,0,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(345,p 0x2141ac4272d464c4a0a9473111ca40c51862883142),(345,p 0x2141ac366ad464c4a0a9473111ca40c51862883142),(344,p 0x426b5864c5a8b94941120e61a2948),(1035,p 0x39ce)] ?_
  decide +kernel

theorem step148598 : Forces 17 181 17 [1,6,11,0,14,9,0,12,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step148599 : Forces 17 181 17 [1,6,11,16,14,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step177608 : Forces 17 181 20 [1,6,11,0,14,9,16,12,0,4,0,8,0,10,3,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177609 : Forces 17 181 20 [1,6,11,19,14,9,16,12,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step177610 : Forces 17 181 20 [1,6,11,0,14,9,16,12,19,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step177611 : Forces 17 181 20 [1,6,11,0,14,9,16,12,0,4,19,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step177612 : Forces 17 181 20 [1,6,11,0,14,9,16,12,0,4,0,8,19,10,3,2] [] Required := by
  refine collision 5 8 11 14 37 ?_
  decide +kernel

theorem step176550 : Forces 17 181 19 [1,6,11,0,14,9,16,12,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step177608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177610⟩, True.intro⟩, step177611⟩, True.intro⟩, step177612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169877 : Forces 17 181 18 [1,6,11,0,14,9,16,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 0 3 ?_ step176550
  decide +kernel

theorem step148600 : Forces 17 181 17 [1,6,11,0,14,9,16,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 1 3 ?_ step169877
  decide +kernel

theorem step148601 : Forces 17 181 17 [1,6,11,0,14,9,0,12,16,4,0,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step148602 : Forces 17 181 17 [1,6,11,0,14,9,0,12,0,4,16,8,0,10,3,2] [] Required := by
  refine priced 9997 [(286,p 0x10a0d6106ac835464c4a0b94730939488e41862083102),(285,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(143,p 0x10a0d60e6ac6b5464c4a0a94730839478c41862083102),(143,p 0xd6b452524473982108)] ?_
  decide +kernel

theorem step148603 : Forces 17 181 17 [1,6,11,0,14,9,0,12,0,4,0,8,16,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a0b94730939478c41862083102),(4,p 0x426ad464b4a0b94730839478c41862083102),(12,p 0x3a6ad464b4a0a92730839478c41852082902),(8,p 0x3262d45ca4a0990730739458841842082102),(4,p 0x64b5a852524473982108),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step117447 : Forces 17 181 16 [1,6,11,0,14,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148599⟩, True.intro⟩, True.intro⟩, step148600⟩, True.intro⟩, step148601⟩, True.intro⟩, step148602⟩, True.intro⟩, step148603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92914 : Forces 17 181 15 [1,6,11,0,14,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117447
  decide +kernel

theorem step148604 : Forces 17 181 17 [1,6,11,0,0,9,14,12,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148605 : Forces 17 181 17 [1,6,11,16,0,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10004 [(233,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(1162,p 0x84d6b0c98b51529281e2948),(465,p 0x74d6b0c98b51529281a2948),(466,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step177613 : Forces 17 181 20 [1,6,11,0,16,9,14,12,0,4,0,8,0,10,3,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177614 : Forces 17 181 20 [1,6,11,19,16,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 5 8 35 ?_
  decide +kernel

theorem step177615 : Forces 17 181 20 [1,6,11,0,16,9,14,12,19,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step177616 : Forces 17 181 20 [1,6,11,0,16,9,14,12,0,4,19,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step177617 : Forces 17 181 20 [1,6,11,0,16,9,14,12,0,4,0,8,19,10,3,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step176551 : Forces 17 181 19 [1,6,11,0,16,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step177613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177615⟩, True.intro⟩, step177616⟩, True.intro⟩, step177617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169878 : Forces 17 181 18 [1,6,11,0,16,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 0 3 ?_ step176551
  decide +kernel

theorem step148606 : Forces 17 181 17 [1,6,11,0,16,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 1 3 ?_ step169878
  decide +kernel

theorem step148607 : Forces 17 181 17 [1,6,11,0,0,9,14,12,16,4,0,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step148608 : Forces 17 181 17 [1,6,11,0,0,9,14,12,0,4,16,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step148609 : Forces 17 181 17 [1,6,11,0,0,9,14,12,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step117448 : Forces 17 181 16 [1,6,11,0,0,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148605⟩, step148606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148607⟩, True.intro⟩, step148608⟩, True.intro⟩, step148609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92915 : Forces 17 181 15 [1,6,11,0,0,9,14,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117448
  decide +kernel

theorem step92916 : Forces 17 181 15 [1,6,11,0,0,9,0,12,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step92917 : Forces 17 181 15 [1,6,11,0,0,9,0,12,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step92918 : Forces 17 181 15 [1,6,11,0,0,9,0,12,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73507 : Forces 17 181 14 [1,6,11,0,0,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step92912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92913⟩, step92914⟩, True.intro⟩, step92915⟩, True.intro⟩, step92916⟩, True.intro⟩, step92917⟩, True.intro⟩, step92918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56305 : Forces 17 181 13 [1,6,11,0,0,9,0,12,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73507
  decide +kernel

theorem step56306 : Forces 17 181 13 [1,6,11,0,0,9,0,0,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step56307 : Forces 17 181 13 [1,6,11,0,0,9,0,0,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4d11ce7162108)] ?_
  decide +kernel

theorem step56308 : Forces 17 181 13 [1,6,11,0,0,9,0,0,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e62678c41862083102),(4,p 0x109ab5195d728e62278c41862083102),(12,p 0xe9ab5195d524e62278c41852082902),(8,p 0xc98b51755320e61e58841842082102),(4,p 0xc96b5154511ce61a2108),(2,p 0x5ad64d11ce7162108)] ?_
  decide +kernel

theorem step30930 : Forces 17 181 12 [1,6,11,0,0,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56302⟩, step56303⟩, True.intro⟩, step56304⟩, step56305⟩, step56306⟩, True.intro⟩, step56307⟩, True.intro⟩, step56308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30931 : Forces 17 181 12 [1,6,0,11,0,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 1000003 [(3546,p 0x8506b10a0b51b6592ce62641483c718838c2),(3546,p 0x8506b10a0b51b65728e62241483c618830c2),(14185,p 0x8506b10a0b51965728e62241483c618830c2),(47872,p 0x8506b0d9ab5195d528e622394834518828c2),(8865,p 0x84e6b0c98b51755120e61e314824418820c2),(21277,p 0x84d6b0c98b51755120e61a314824418820c2),(14184,p 0x35ad325ad45513c7398294a24318818c2)] ?_
  decide +kernel

theorem step30932 : Forces 17 181 12 [1,6,0,0,11,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 28 [(1,p 0x8506b10a0b51b65728e61472913c618830c2),(1,p 0x8506b0d9ab5195d524e610728f34618830c2),(1,p 0x6b5a2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step56309 : Forces 17 181 13 [1,6,0,0,0,9,11,0,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step92919 : Forces 17 181 15 [1,6,12,0,0,9,11,0,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e29062678c41862083102),(4,p 0x42835884d5a8cae5a0e29062278c41862083102),(12,p 0x42835874d5a8cae520e25062278c41852082902),(8,p 0x426b5864c5a8baa4a0e21061e58841842082102),(4,p 0x35ad325ad455121071a2108),(2,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step92920 : Forces 17 181 15 [1,6,12,14,0,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0c98b51754941c420c3c62902946),(1,p 0xd6b4c96b51544841c314a),(1,p 0x5ad64c8420294a)] ?_
  decide +kernel

theorem step92921 : Forces 17 181 15 [1,6,12,0,14,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(329,p 0x2141ac4282d46d92d0714830a41488e41872083902),(263,p 0x2141ac366ad4655290714830841478c41852082902),(132,p 0x10a0d619316a2aa92838841868841842082102),(723,p 0x35ad2e5ad45484202108),(592,p 0x4210)] ?_
  decide +kernel

theorem step148610 : Forces 17 181 17 [1,6,12,0,0,9,11,14,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148611 : Forces 17 181 17 [1,6,12,16,0,9,11,14,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step148612 : Forces 17 181 17 [1,6,12,0,16,9,11,14,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step148613 : Forces 17 181 17 [1,6,12,0,0,9,11,14,16,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step148614 : Forces 17 181 17 [1,6,12,0,0,9,11,14,0,4,16,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step148615 : Forces 17 181 17 [1,6,12,0,0,9,11,14,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step117449 : Forces 17 181 16 [1,6,12,0,0,9,11,14,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148611⟩, step148612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148613⟩, True.intro⟩, step148614⟩, True.intro⟩, step148615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92922 : Forces 17 181 15 [1,6,12,0,0,9,11,14,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117449
  decide +kernel

theorem step92923 : Forces 17 181 15 [1,6,12,0,0,9,11,0,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step92924 : Forces 17 181 15 [1,6,12,0,0,9,11,0,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step92925 : Forces 17 181 15 [1,6,12,0,0,9,11,0,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e29062678c41862083102),(4,p 0x84d5a8cae5a0e29062278c41862083102),(12,p 0x74d5a8cae520e25062278c41852082902),(8,p 0x64c5a8baa4a0e21061e58841842082102),(4,p 0x325ad455121071a2108),(2,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step73508 : Forces 17 181 14 [1,6,12,0,0,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step92919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92920⟩, step92921⟩, True.intro⟩, True.intro⟩, step92922⟩, step92923⟩, True.intro⟩, step92924⟩, True.intro⟩, step92925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56310 : Forces 17 181 13 [1,6,12,0,0,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73508
  decide +kernel

theorem step56311 : Forces 17 181 13 [1,6,0,12,0,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(270,p 0x4283588505a8db2620e2d062641483c718838c2),(271,p 0x4283586cd5a8cae520e290622394834518828c2),(135,p 0x42835864c5a8caa520e21061e31482c418820c2),(270,p 0x42735864c5a8baa420e21061e314824418820c2),(135,p 0x842018c6),(541,p 0x18c6)] ?_
  decide +kernel

theorem step56312 : Forces 17 181 13 [1,6,0,0,12,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(429,p 0x4283588505a8cb25a0e29061482913c718838c2),(142,p 0x42835874d5a8cae520e290610828f34518828c2),(143,p 0x4283586cd5a8caa520e250610828d2c418820c2),(143,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step56313 : Forces 17 181 13 [1,6,0,0,0,9,11,12,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10005 [(340,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(185,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(277,p 0x2141ac3262d45ca4a04a4e3cd24418820c2),(31,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(371,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step56314 : Forces 17 181 13 [1,6,0,0,0,9,11,0,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(31,p 0x4283588505a882d264c41c620c5533c718838c2),(247,p 0x4283588505a86ad264c41c5a0c5533c718838c2),(31,p 0x4283588505a86ad264c41c5a0c5513c718838c2),(526,p 0x42835864c5a862d254a41c420c3cd24418820c2),(448,p 0x1ad68b5ac42102c91c318818c2),(93,p 0xb5ac59218c6),(680,p 0x59218c6),(92,p 0x1218c6)] ?_
  decide +kernel

theorem step56315 : Forces 17 181 13 [1,6,0,0,0,9,11,0,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step56316 : Forces 17 181 13 [1,6,0,0,0,9,11,0,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step30933 : Forces 17 181 12 [1,6,0,0,0,9,11,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56310⟩, step56311⟩, step56312⟩, True.intro⟩, True.intro⟩, step56313⟩, step56314⟩, True.intro⟩, step56315⟩, True.intro⟩, step56316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56317 : Forces 17 181 13 [1,6,0,0,0,9,0,11,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step92926 : Forces 17 181 15 [1,6,12,0,0,9,0,11,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92927 : Forces 17 181 15 [1,6,12,14,0,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(345,p 0x2141ac4272d464c4a0a9473111ca40c51862883142),(345,p 0x2141ac366ad464c4a0a9473111ca40c51862883142),(344,p 0x426b5864c5a8b94941120e61a2948),(1035,p 0x39ce)] ?_
  decide +kernel

theorem step92928 : Forces 17 181 15 [1,6,12,0,14,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 204 [(7,p 0x2141ac4282d464c4a0b94730a39488e41862083102),(4,p 0x2141ac3a6ad464c4a0a94730839478c41862083102),(4,p 0x2141ac366ad464b4a0a94730839468c41852082902),(1,p 0x2141ac3262d45ca4a0a90730839468a41842082102)] ?_
  decide +kernel

theorem step148616 : Forces 17 181 17 [1,6,12,0,0,9,14,11,0,4,0,8,0,10,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148617 : Forces 17 181 17 [1,6,12,16,0,9,14,11,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step148618 : Forces 17 181 17 [1,6,12,0,16,9,14,11,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step148619 : Forces 17 181 17 [1,6,12,0,0,9,14,11,16,4,0,8,0,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d431691e68a41842082102),(1,p 0x1ad6972d6a1a2108),(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step148620 : Forces 17 181 17 [1,6,12,0,0,9,14,11,0,4,16,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step148621 : Forces 17 181 17 [1,6,12,0,0,9,14,11,0,4,0,8,16,10,3,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step117450 : Forces 17 181 16 [1,6,12,0,0,9,14,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step148616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148617⟩, step148618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148619⟩, True.intro⟩, step148620⟩, True.intro⟩, step148621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92929 : Forces 17 181 15 [1,6,12,0,0,9,14,11,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 16 ?_ step117450
  decide +kernel

theorem step92930 : Forces 17 181 15 [1,6,12,0,0,9,0,11,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step92931 : Forces 17 181 15 [1,6,12,0,0,9,0,11,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step92932 : Forces 17 181 15 [1,6,12,0,0,9,0,11,0,4,0,8,14,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step73509 : Forces 17 181 14 [1,6,12,0,0,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step92926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92927⟩, step92928⟩, True.intro⟩, step92929⟩, True.intro⟩, step92930⟩, True.intro⟩, step92931⟩, True.intro⟩, step92932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56318 : Forces 17 181 13 [1,6,12,0,0,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 13 15 ?_ step73509
  decide +kernel

theorem step56319 : Forces 17 181 13 [1,6,0,12,0,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10002 [(189,p 0x4283588505a8c98941728e62241483c618830c2),(188,p 0x42835874d5a8c98941528e622394834618830c2),(189,p 0x42835874d5a8c98941528e622394834518828c2),(189,p 0x4283586cd5a8c96941528e622394834518828c2),(188,p 0x426b5864c5a8b94941120e61a294824418820c2),(378,p 0x739c18c6)] ?_
  decide +kernel

theorem step56320 : Forces 17 181 13 [1,6,0,0,12,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 50 [(1,p 0x4283588505a8c98941728e61472913c618830c2),(1,p 0x42835884d5a8c98941728e612728f34618830c2),(1,p 0x42835874d5a8c96941528e610728f34518828c2),(1,p 0x4283586cd5a8c96941524e610728f34518828c2)] ?_
  decide +kernel

theorem step56321 : Forces 17 181 13 [1,6,0,0,0,9,12,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 10005 [(340,p 0x4283588505a8d98940c49c5a4c5513c718838c2),(185,p 0x4283586cd5a8c96940a49c524c44f34518828c2),(277,p 0x2141ac3262d45ca4a04a4e3cd24418820c2),(31,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(371,p 0x1218c6),(833,p 0x18c6)] ?_
  decide +kernel

theorem step56322 : Forces 17 181 13 [1,6,0,0,0,9,0,11,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(411,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52,p 0x42835874d5a862d231682a51cc44f34618830c2),(51,p 0x4283586cd5a862d231682a51cc44f34618830c2),(52,p 0x4283586cd5a862d22d682a49cc44f34518828c2),(308,p 0x42835864c5a862d22d682a49cc3cd2c418820c2),(51,p 0x2139ac3262d42d692641cc34d24418820c2),(283,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step56323 : Forces 17 181 13 [1,6,0,0,0,9,0,11,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 10007 [(541,p 0x42835841ab20d51b31282e59cc45134618830c2),(540,p 0x1ad69525282239cc34924318818c2),(270,p 0x1ad6894a439ce2c91c318818c2),(541,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step56324 : Forces 17 181 13 [1,6,0,0,0,9,0,11,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step30934 : Forces 17 181 12 [1,6,0,0,0,9,0,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step56317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56318⟩, step56319⟩, step56320⟩, True.intro⟩, step56321⟩, True.intro⟩, step56322⟩, True.intro⟩, step56323⟩, True.intro⟩, step56324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30935 : Forces 17 181 12 [1,6,0,0,0,9,0,0,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step30936 : Forces 17 181 12 [1,6,0,0,0,9,0,0,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step30937 : Forces 17 181 12 [1,6,0,0,0,9,0,0,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step13593 : Forces 17 181 11 [1,6,0,0,0,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step30929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30930⟩, step30931⟩, step30932⟩, True.intro⟩, step30933⟩, step30934⟩, step30935⟩, True.intro⟩, step30936⟩, True.intro⟩, step30937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
