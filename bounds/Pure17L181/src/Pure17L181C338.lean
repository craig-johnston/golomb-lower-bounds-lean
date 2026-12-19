import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39035 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39036 : Forces 17 181 13 [1,3,12,0,0,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step61704 : Forces 17 181 14 [1,3,0,12,0,6,0,0,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61705 : Forces 17 181 14 [1,3,13,12,0,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step61706 : Forces 17 181 14 [1,3,0,12,13,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 137 [(1,p 0x2141ac426ad4316932b94730939441c83c718838c2),(2,p 0x2141ac426ad4316932b94730939439c834618830c2),(1,p 0x2141ac426ad431692eb94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(1,p 0x2141ac3a6ad431692ea94730839439c834618830c2),(1,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(1,p 0x2141ac3662d431692ea92730839439c834518828c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step97871 : Forces 17 181 16 [1,3,0,12,0,6,13,0,11,10,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97872 : Forces 17 181 16 [1,3,15,12,0,6,13,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step97873 : Forces 17 181 16 [1,3,0,12,15,6,13,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step97874 : Forces 17 181 16 [1,3,0,12,0,6,13,15,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(199,p 0x10a0d621416a1ab48c5a062ce2d662a49483c718838c2),(132,p 0x42835874d5a862d2316822394834618830c2),(861,p 0x2139ac3262d42d691e314824418820c2),(265,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step97875 : Forces 17 181 16 [1,3,0,12,0,6,13,0,11,10,15,8,0,9,5,2] [] Required := by
  refine priced 5002 [(230,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(115,p 0x42735835ab2a4a0e25061e314824418820c2),(287,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step97876 : Forces 17 181 16 [1,3,0,12,0,6,13,0,11,10,0,8,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78104 : Forces 17 181 15 [1,3,0,12,0,6,13,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step97871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97872⟩, True.intro⟩, step97873⟩, True.intro⟩, True.intro⟩, step97874⟩, True.intro⟩, True.intro⟩, step97875⟩, True.intro⟩, step97876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61707 : Forces 17 181 14 [1,3,0,12,0,6,13,0,11,10,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step78104
  decide +kernel

theorem step61708 : Forces 17 181 14 [1,3,0,12,0,6,0,13,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(555,p 0x109cd619316a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step61709 : Forces 17 181 14 [1,3,0,12,0,6,0,0,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step61710 : Forces 17 181 14 [1,3,0,12,0,6,0,0,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step39037 : Forces 17 181 13 [1,3,0,12,0,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step61704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61705⟩, True.intro⟩, step61706⟩, True.intro⟩, step61707⟩, step61708⟩, True.intro⟩, True.intro⟩, step61709⟩, True.intro⟩, step61710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39038 : Forces 17 181 13 [1,3,0,0,12,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step61711 : Forces 17 181 14 [1,3,0,0,0,6,12,0,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61712 : Forces 17 181 14 [1,3,13,0,0,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step97877 : Forces 17 181 16 [1,3,0,13,0,6,12,0,11,10,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step97878 : Forces 17 181 16 [1,3,15,13,0,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step97879 : Forces 17 181 16 [1,3,0,13,15,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step97880 : Forces 17 181 16 [1,3,0,13,0,6,12,15,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(199,p 0x10a0d621416a1ab48c5a062ce2d662a49483c718838c2),(132,p 0x42835874d5a862d2316822394834618830c2),(861,p 0x2139ac3262d42d691e314824418820c2),(265,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step97881 : Forces 17 181 16 [1,3,0,13,0,6,12,0,11,10,15,8,0,9,5,2] [] Required := by
  refine priced 5002 [(230,p 0x10a0d6106ac835435a932620e2d062641483c718838c2),(115,p 0x42735835ab2a4a0e25061e314824418820c2),(287,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step97882 : Forces 17 181 16 [1,3,0,13,0,6,12,0,11,10,0,8,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78105 : Forces 17 181 15 [1,3,0,13,0,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step97877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97878⟩, True.intro⟩, step97879⟩, True.intro⟩, True.intro⟩, step97880⟩, True.intro⟩, True.intro⟩, step97881⟩, True.intro⟩, step97882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61713 : Forces 17 181 14 [1,3,0,13,0,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step78105
  decide +kernel

theorem step61714 : Forces 17 181 14 [1,3,0,0,13,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(410,p 0x2141ac4282d43569325a0e29061482913c718838c2),(82,p 0x2141ac3e6ad431692e520e290614829134618830c2),(164,p 0x2141ac3662d431692a520e250610828f2c418820c2),(574,p 0x6b5a2d6b1084091c318818c2),(245,p 0x4210)] ?_
  decide +kernel

theorem step61715 : Forces 17 181 14 [1,3,0,0,0,6,12,13,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(24,p 0x2141ac4282d4356918b40c59c62cc5533c718838c2),(142,p 0x10a0d61d356a18b48c5a05ace4d134618830c2),(452,p 0x8506b0d98b50c5a45ad044f2c418820c2),(593,p 0x42735864c5a85ad23cd24418820c2),(404,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step61716 : Forces 17 181 14 [1,3,0,0,0,6,12,0,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step61717 : Forces 17 181 14 [1,3,0,0,0,6,12,0,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step39039 : Forces 17 181 13 [1,3,0,0,0,6,12,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step61711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61712⟩, step61713⟩, step61714⟩, True.intro⟩, True.intro⟩, step61715⟩, True.intro⟩, True.intro⟩, step61716⟩, True.intro⟩, step61717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39040 : Forces 17 181 13 [1,3,0,0,0,6,0,12,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 1000003 [(5848,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52632,p 0x42835874d5a862d231682a51cc44f34618830c2),(35087,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(5848,p 0x1ad6992d6a2239cc3491c318818c2),(8772,p 0x1ad6992d6a1e39cc3491c318818c2),(14620,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step39041 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step39042 : Forces 17 181 13 [1,3,0,0,0,6,0,0,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step19954 : Forces 17 181 12 [1,3,0,0,0,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step39035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39036⟩, step39037⟩, step39038⟩, True.intro⟩, step39039⟩, step39040⟩, True.intro⟩, True.intro⟩, step39041⟩, True.intro⟩, step39042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19955 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,10,11,8,0,9,5,2] [] Required := by
  refine priced 10001 [(177,p 0x8506b0835641aa36cb259cc4d13c718838c2),(44,p 0x8506b0835641aa36cb259cc45134618830c2),(353,p 0x8506b0835639aa32cae51cc45134618830c2),(44,p 0x8506b0835639aa32cae51cc44f34618830c2),(88,p 0x1d35ac2e9a239cc34924418820c2),(89,p 0x35ad2689e39cc2c91c318818c2),(331,p 0xd6b49a239ce2c91c318818c2),(88,p 0x9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19956 : Forces 17 181 12 [1,3,0,0,0,6,0,0,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8271 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 9997 [(63,p 0x10a0d6106ad0b6cb259cc4d13c718838c2),(143,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(80,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(143,p 0x10a0d6106acdb2cae51cc44f34618830c2),(269,p 0x10a0d6106acdb2bae51cc44f34618830c2),(48,p 0x109ed60d6accaeaa649cc3cd24418820c2),(143,p 0xd6b4aa689e39cc2c91c318818c2),(95,p 0x2a9a278e73091c318818c2),(143,p 0xaa688e73891c318818c2)] ?_
  decide +kernel

theorem step8272 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2cae51cc4cf34618830c2),(4,p 0x42db2bae51cc44f34618830c2),(12,p 0x3adb2baa49cc44f34518828c2),(8,p 0x32caeaa641cc3cb24418820c2),(4,p 0x32baa8a239cc3491c318818c2),(2,p 0xbaa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3255 : Forces 17 181 10 [1,3,0,0,0,6,0,0,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x8507350c2db2cae51cc4cf34618830c2),(4,p 0x8507350c2db2bae51cc44f34618830c2),(12,p 0x8507350badb2baa49cc44f34518828c2),(8,p 0x850734db2caeaa641cc3cb24418820c2),(4,p 0x10738cb2baa8a239cc3491c318818c2),(2,p 0x41ce32baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8273 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,0,0,0,8,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x42839a8616d965728e62678c41862083102),(4,p 0x42839a8616d95d728e62278c41862083102),(12,p 0x42839a85d6d95d524e62278c41852082902),(8,p 0x42839a6d965755320e61e58841842082102),(4,p 0x839c6595d54511ce61a2108),(2,p 0x20e7195d54d11ce7162108)] ?_
  decide +kernel

theorem step8274 : Forces 17 181 11 [1,3,9,10,0,6,0,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(333,p 0x2141cd430b6caeb9473111ca40c51862883142),(334,p 0x2141cd430b6caea9473111ca40c51862883142),(333,p 0x42839a6d965755320e61e2948),(333,p 0xaa64210)] ?_
  decide +kernel

theorem step8275 : Forces 17 181 11 [1,3,9,0,10,6,0,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x2141cd42eb6baea92730839468c41862083102),(1667,p 0x39ce32baa9a239ce),(833,p 0x5494a439ce)] ?_
  decide +kernel

theorem step8276 : Forces 17 181 11 [1,3,9,0,0,6,10,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141cd430b6dae5a0e29062678e41862083102),(555,p 0x2141cd36caeaa6420e21061e48841842082102),(556,p 0xcaeaa64210)] ?_
  decide +kernel

theorem step19957 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,0,8,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2141cd430b6c98941728e62678c41862083102),(4,p 0x2141cd430b6c96941728e62278c41862083102),(12,p 0x2141cd42eb6c96941524e62278c41852082902),(8,p 0x2141cd36cb2b94941320e61e58841842082102),(4,p 0x10738cb2b9494911ce61a2108),(2,p 0x41ce32baa4a521ce7162108)] ?_
  decide +kernel

theorem step19958 : Forces 17 181 12 [1,3,9,11,0,6,0,10,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(575,p 0x10a0e6a185b64b4a0b9473111ca40c51862883142),(115,p 0x10a0e6a16db64b4a0a9473111ca40c51862883142),(115,p 0x2141cd36caea94941120e61a2948),(229,p 0x84e734db2baa5250448398314a),(115,p 0x84e734db2baa5250447398314a)] ?_
  decide +kernel

theorem step19959 : Forces 17 181 12 [1,3,9,0,11,6,0,10,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(62,p 0x10a0e6a185b64c4a0b94730a39488e41872083902),(61,p 0x10a0e6a185b64c4a0b94730939478c41862083102),(62,p 0x10a0e6a185b64b4a0b94730939478c41862083102),(556,p 0x10a0e6a185b64b4a0a94730939478c41862083102),(123,p 0x10a0e69b5d75494a089073073942108),(371,p 0xe738baa4a52)] ?_
  decide +kernel

theorem step19960 : Forces 17 181 12 [1,3,9,0,0,6,11,10,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(81,p 0x10a0e6a18616cd4a0624e2d262a89041882084102),(80,p 0x10a0e6a185d6cc4a05a4e2d262a89041882084102),(323,p 0x10a0e6a185b64b4a0524e29262678c41862083102),(645,p 0x850734db6baa525025271e48841842082102),(323,p 0xcae5294),(161,p 0x2e5294),(322,p 0x5294)] ?_
  decide +kernel

theorem step19961 : Forces 17 181 12 [1,3,9,0,0,6,0,10,11,0,0,0,8,0,5,2] [] Required := by
  refine priced 9998 [(519,p 0x10a0e6a185b314918a41728e62678c41862083102),(130,p 0x10a0e6a175b314916a41528e62668c41862083102),(130,p 0x10a0e69d6572d4914a41320e61e58841842082102),(130,p 0x10a0e69b6572d4914a41120e61a48841842082102),(130,p 0x10a0e69b657294914a41120e61a48841842082102)] ?_
  decide +kernel

theorem step78106 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,0,8,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step78107 : Forces 17 181 15 [1,3,9,14,0,6,0,10,0,11,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(575,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(689,p 0x10a0e69b64b5a8a94941120e61a2948),(230,p 0x839c6d92d6a2a5250448398314a)] ?_
  decide +kernel

theorem step78108 : Forces 17 181 15 [1,3,9,0,14,6,0,10,0,11,0,0,8,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x8507350c26ad464b4a0a94730939478c41862083102),(1,p 0x8507350ba6ad464b4a0a94730939478c41862083102),(1,p 0x8507350ba6ad464b4a0a94730839468c41862083102),(1,p 0x10a0e69b64b5a8a92941120e6122106),(2,p 0xe738c96b5894a439ce)] ?_
  decide +kernel

theorem step97883 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,0,8,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step97884 : Forces 17 181 16 [1,3,9,15,0,6,14,10,0,11,0,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step97885 : Forces 17 181 16 [1,3,9,0,15,6,14,10,0,11,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(321,p 0x42839a861416a3662502d2716930a49488e41872083902),(121,p 0x42839a85d356a325a50292714930949478c41862083102),(201,p 0x2141cd42e9ab5172d2814938a49878c41862083102),(361,p 0x84f734dae5ad45494a02108),(161,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step97886 : Forces 17 181 16 [1,3,9,0,0,6,14,10,15,11,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a85ad22d682268a41852082902)] ?_
  decide +kernel

theorem step122965 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,15,0,8,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step122966 : Forces 17 181 17 [1,3,9,16,0,6,14,10,0,11,15,0,8,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141cd427b16358a325a5029271493111ca40c51862883142),(161,p 0x2141cd366b16318a2e525025271e2948),(162,p 0x10a0e69b358b18c51529281a2948),(161,p 0x10a0e69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step122967 : Forces 17 181 17 [1,3,9,0,16,6,14,10,0,11,15,0,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141cd427b16358a325a50292714930949478c41862083102),(370,p 0x213dcd3663165494a02108)] ?_
  decide +kernel

theorem step122968 : Forces 17 181 17 [1,3,9,0,0,6,14,10,16,11,15,0,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step122969 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,15,16,8,0,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step122970 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,15,0,8,16,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step97887 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,15,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step122965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122966⟩, step122967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122968⟩, True.intro⟩, True.intro⟩, step122969⟩, True.intro⟩, step122970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122971 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,0,15,8,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step122972 : Forces 17 181 17 [1,3,9,16,0,6,14,10,0,11,0,15,8,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x2141cd20e61b356a32525029271493111ca40c51862883142),(1177,p 0x2139cd325ad45494a0314a)] ?_
  decide +kernel

theorem step122973 : Forces 17 181 17 [1,3,9,0,16,6,14,10,0,11,0,15,8,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x2141cd20e61f356a325a50292714930949478c41862083102),(1,p 0x2141cd325ad45494a02108),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step122974 : Forces 17 181 17 [1,3,9,0,0,6,14,10,16,11,0,15,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839874d5a862d22d682268c41852082902)] ?_
  decide +kernel

theorem step151788 : Forces 17 181 18 [1,3,9,0,0,6,14,10,0,11,16,15,8,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step151789 : Forces 17 181 18 [1,3,9,17,0,6,14,10,0,11,16,15,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step151790 : Forces 17 181 18 [1,3,9,0,17,6,14,10,0,11,16,15,8,0,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step151791 : Forces 17 181 18 [1,3,9,0,0,6,14,10,17,11,16,15,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step151792 : Forces 17 181 18 [1,3,9,0,0,6,14,10,0,11,16,15,8,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step122975 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,16,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step151788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151789⟩, step151790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122976 : Forces 17 181 17 [1,3,9,0,0,6,14,10,0,11,0,15,8,16,5,2] [] Required := by
  refine collision 11 13 13 16 23 ?_
  decide +kernel

theorem step97888 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step122971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122972⟩, step122973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122974⟩, True.intro⟩, step122975⟩, True.intro⟩, True.intro⟩, step122976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97889 : Forces 17 181 16 [1,3,9,0,0,6,14,10,0,11,0,0,8,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78109 : Forces 17 181 15 [1,3,9,0,0,6,14,10,0,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step97883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97884⟩, step97885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97886⟩, True.intro⟩, step97887⟩, step97888⟩, True.intro⟩, step97889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78110 : Forces 17 181 15 [1,3,9,0,0,6,0,10,14,11,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0x8507350c26ad4356918b41728e62678c41862083102),(68,p 0x8507350ba6ad4316916b41528e62668c41862083102),(304,p 0x8507350ba6ad4316916b41528e62268c41862083102),(338,p 0x42839a6db2d6a16b49320e61e58841842082102),(169,p 0x850734db25ad44483986922106)] ?_
  decide +kernel

theorem step97890 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,14,0,8,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step97891 : Forces 17 181 16 [1,3,9,15,0,6,0,10,0,11,14,0,8,0,5,2] [] Required := by
  refine priced 10005 [(118,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(353,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(353,p 0x10a0e69b358b18c51729282641cc3c62902946),(352,p 0x850734d9ac58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step97892 : Forces 17 181 16 [1,3,9,0,15,6,0,10,0,11,14,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a85062c6b1464b4a0a94730939478c41862083102),(1,p 0x1ce7094a439ce)] ?_
  decide +kernel

theorem step97893 : Forces 17 181 16 [1,3,9,0,0,6,15,10,0,11,14,0,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step97894 : Forces 17 181 16 [1,3,9,0,0,6,0,10,15,11,14,0,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step97895 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,14,15,8,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x42839a41cc20e58e728d98941728e62678c41862083102),(179,p 0x2141cd20e61072cc98941528e62278c41862083102),(178,p 0x2141cd20e61072cc96941528e62278c41862083102),(179,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step97896 : Forces 17 181 16 [1,3,9,0,0,6,0,10,0,11,14,0,8,15,5,2] [] Required := by
  refine priced 10000 [(476,p 0x109ec58d628c96941524e62268c41862083102),(714,p 0x6cc62ca92941120e61a48841842082102),(715,p 0x1b318b2a4a504483986922106),(952,p 0x94a4294a)] ?_
  decide +kernel

theorem step78111 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step97890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97891⟩, step97892⟩, True.intro⟩, step97893⟩, True.intro⟩, step97894⟩, True.intro⟩, True.intro⟩, step97895⟩, True.intro⟩, step97896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78112 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,14,8,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0x850734839884e5a8d96941528e62678c41862083102),(334,p 0x850734839874d5a8c96941528e62268c41862083102),(333,p 0x85073473986cc5a8b94941320e61e58841842082102)] ?_
  decide +kernel

theorem step78113 : Forces 17 181 15 [1,3,9,0,0,6,0,10,0,11,0,0,8,14,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2174d5a8c96941524e62268c41862083102),(555,p 0x1b64b5a8a94941120e61a48841842082102),(556,p 0x6d92d6a2a4a504483986922106),(555,p 0x192d6b12948739c314a)] ?_
  decide +kernel

theorem step61718 : Forces 17 181 14 [1,3,9,0,0,6,0,10,0,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step78106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78107⟩, step78108⟩, True.intro⟩, step78109⟩, True.intro⟩, step78110⟩, True.intro⟩, step78111⟩, step78112⟩, True.intro⟩, step78113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39043 : Forces 17 181 13 [1,3,9,0,0,6,0,10,0,11,0,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61718
  decide +kernel

theorem step19962 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,11,0,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step39043
  decide +kernel

theorem step19963 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,11,0,8,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10a0e6a1418b36c96941528e62678c41862083102),(555,p 0x10a0e69b358b32b94941320e61e58841842082102),(556,p 0x5294)] ?_
  decide +kernel

theorem step19964 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,11,8,0,5,2] [] Required := by
  refine priced 9997 [(61,p 0x10a0e6907310b6d98941728e62678c41862083102),(184,p 0x10a0e6907310b6c98941728e62678c41862083102),(62,p 0x10a0e6907310b6c98941528e62278c41862083102),(245,p 0x10a0e6907310b6c96941528e62278c41862083102),(61,p 0x10a0e690730eb6c96941528e62278c41862083102),(123,p 0x10a0e690730db6b94941524e62268a41842082102),(62,p 0x10a0e690730db6b94941524e61e68841842082102),(122,p 0x10a0e690730db6b94941324e61e68841842082102),(62,p 0xa92948739c2108),(245,p 0xa52839ce)] ?_
  decide +kernel

theorem step19965 : Forces 17 181 12 [1,3,9,0,0,6,0,10,0,0,0,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x32baa4a521ce7162108)] ?_
  decide +kernel

theorem step8277 : Forces 17 181 11 [1,3,9,0,0,6,0,10,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step19957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19958⟩, step19959⟩, True.intro⟩, step19960⟩, True.intro⟩, step19961⟩, step19962⟩, step19963⟩, step19964⟩, True.intro⟩, step19965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8278 : Forces 17 181 11 [1,3,9,0,0,6,0,0,10,0,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(123,p 0x2141cd430b66a925d728e62678c41862083102),(184,p 0x2141cd430b66a925d528e62678c41862083102),(82,p 0x2141cd42fb66a925d528e62678c41862083102),(184,p 0x2141cd42fb66a925d528e62278c41862083102),(40,p 0x2141cd3adb25a9255324e61e58841842082102),(450,p 0x2141cd36dae5a9255320e61e58841842082102),(103,p 0x2139cd36bae52924cf1ce61a2108),(204,p 0x5294)] ?_
  decide +kernel

theorem step19966 : Forces 17 181 12 [1,3,9,0,0,6,0,0,0,10,0,0,8,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51965728e62678c41862083102),(4,p 0x2141cd4309ab5195d728e62278c41862083102),(12,p 0x2141cd42e9ab5195d524e62278c41852082902),(8,p 0x2141cd36c98b51755320e61e58841842082102),(4,p 0x41ce32c96b5154511ce61a2108),(2,p 0x41ce325ad64d11ce7162108)] ?_
  decide +kernel

theorem step19967 : Forces 17 181 12 [1,3,9,11,0,6,0,0,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(440,p 0x10a0e6a184d5a8caeb9473111ca40c51862883142),(189,p 0x10a0e6a16cd5a8caea94730f1ca40c51862883142),(189,p 0x2141cd3ad98b51755320e61e3148),(63,p 0x2141cd3ad98b51755120e61e3148),(188,p 0x2141cd36c98b51755120e61e2948),(126,p 0x1ce7192d6b2a89e39cc)] ?_
  decide +kernel

theorem step19968 : Forces 17 181 12 [1,3,9,0,11,6,0,0,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(179,p 0x10a0e6a18505a8db2b96730a39488e41872083902),(535,p 0x10a0e6a17cd5a8caea94730839478c41862083102),(357,p 0x20e7192d6b2a89e39cc),(358,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step19969 : Forces 17 181 12 [1,3,9,0,0,6,11,0,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(198,p 0x10a0e6a18505a8db25a0e2d062a88e41872083902),(297,p 0x10a0e6a174d5a8cae520e29062278c41862083102),(396,p 0x10a0e69d6cc5a8baa4a0e21061e58841842082102),(99,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(60,p 0x10a0e69b64b5a8aa6420e21061e48841842082102),(59,p 0x2139cd36b96b51521081a2108),(99,p 0x39ce325ad64c8420294a)] ?_
  decide +kernel

theorem step78114 : Forces 17 181 15 [1,3,9,0,0,6,0,11,0,10,0,0,8,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step78115 : Forces 17 181 15 [1,3,9,14,0,6,0,11,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(575,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(689,p 0x10a0e69b64b5a8a94941120e61a2948),(230,p 0x839c6d92d6a2a5250448398314a)] ?_
  decide +kernel

theorem step78116 : Forces 17 181 15 [1,3,9,0,14,6,0,11,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x8507350c26ad464b4a0a94730939478c41862083102),(1,p 0x8507350ba6ad464b4a0a94730939478c41862083102),(1,p 0x8507350ba6ad464b4a0a94730839468c41862083102),(1,p 0x10a0e69b64b5a8a92941120e6122106),(2,p 0xe738c96b5894a439ce)] ?_
  decide +kernel

theorem step97897 : Forces 17 181 16 [1,3,9,0,0,6,14,11,0,10,0,0,8,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step97898 : Forces 17 181 16 [1,3,9,15,0,6,14,11,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(588,p 0x42839a85b356a325a5029271493111ca40c51862883142),(1177,p 0x84e734db25ad45494a0314a),(588,p 0x325ad6)] ?_
  decide +kernel

theorem step97899 : Forces 17 181 16 [1,3,9,0,15,6,14,11,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(321,p 0x42839a861416a3662502d2716930a49488e41872083902),(121,p 0x42839a85d356a325a50292714930949478c41862083102),(201,p 0x2141cd42e9ab5172d2814938a49878c41862083102),(361,p 0x84f734dae5ad45494a02108),(161,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step97900 : Forces 17 181 16 [1,3,9,0,0,6,14,11,15,10,0,0,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step97901 : Forces 17 181 16 [1,3,9,0,0,6,14,11,0,10,15,0,8,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step97902 : Forces 17 181 16 [1,3,9,0,0,6,14,11,0,10,0,15,8,0,5,2] [] Required := by
  refine priced 9998 [(133,p 0x42839a41cc4282d46cd4a05a4e2d262a88e41872083902),(334,p 0x42839a41cc3e6ad464b4a0524e29262278c41862083102),(66,p 0x42839a41cc3a6ad464b4a0524e29262268c41852082902),(200,p 0x42839a41cc366ad45ca4a0524e25262268a41842082102),(267,p 0x2141cd1ce61b316a2e525025271e58841842082102)] ?_
  decide +kernel

theorem step97903 : Forces 17 181 16 [1,3,9,0,0,6,14,11,0,10,0,0,8,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78117 : Forces 17 181 15 [1,3,9,0,0,6,14,11,0,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step97897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97898⟩, step97899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97900⟩, True.intro⟩, step97901⟩, step97902⟩, True.intro⟩, step97903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78118 : Forces 17 181 15 [1,3,9,0,0,6,0,11,14,10,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(126,p 0x8507350c26ad4356918b41728e62678c41862083102),(479,p 0x8507350ba6ad4316916b41528e62268c41862083102),(25,p 0x8507350b66ad4316916b41528e62268c41852082902),(428,p 0x42839a6db316a16b49320e61e58841842082102),(227,p 0x2139cd36b96b5111ce61a2108),(75,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step97904 : Forces 17 181 16 [1,3,9,0,0,6,0,11,0,10,14,0,8,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step97905 : Forces 17 181 16 [1,3,9,15,0,6,0,11,0,10,14,0,8,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step122977 : Forces 17 181 17 [1,3,9,0,15,6,0,11,0,10,14,0,8,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step122978 : Forces 17 181 17 [1,3,9,16,15,6,0,11,0,10,14,0,8,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step151793 : Forces 17 181 18 [1,3,9,0,15,6,16,11,0,10,14,0,8,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step151794 : Forces 17 181 18 [1,3,9,17,15,6,16,11,0,10,14,0,8,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step151795 : Forces 17 181 18 [1,3,9,0,15,6,16,11,17,10,14,0,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step151796 : Forces 17 181 18 [1,3,9,0,15,6,16,11,0,10,14,17,8,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0x10a0e690730839641ca366a502d2716930a49488e41872083902),(535,p 0x42839a41cc20e5992d2814938a49878c41862083102),(893,p 0xe7384a52)] ?_
  decide +kernel

theorem step151797 : Forces 17 181 18 [1,3,9,0,15,6,16,11,0,10,14,0,8,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step122979 : Forces 17 181 17 [1,3,9,0,15,6,16,11,0,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step151793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151795⟩, True.intro⟩, True.intro⟩, step151796⟩, True.intro⟩, step151797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122980 : Forces 17 181 17 [1,3,9,0,15,6,0,11,16,10,14,0,8,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(834,p 0x1ce70c63039ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step122981 : Forces 17 181 17 [1,3,9,0,15,6,0,11,0,10,14,16,8,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step122982 : Forces 17 181 17 [1,3,9,0,15,6,0,11,0,10,14,0,8,16,5,2] [] Required := by
  refine collision 4 6 13 15 21 ?_
  decide +kernel

theorem step97906 : Forces 17 181 16 [1,3,9,0,15,6,0,11,0,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step122977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122978⟩, True.intro⟩, True.intro⟩, step122979⟩, True.intro⟩, step122980⟩, True.intro⟩, True.intro⟩, step122981⟩, True.intro⟩, step122982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122983 : Forces 17 181 17 [1,3,9,0,0,6,15,11,0,10,14,0,8,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step122984 : Forces 17 181 17 [1,3,9,16,0,6,15,11,0,10,14,0,8,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141cd427b16358a325a5029271493111ca40c51862883142),(161,p 0x2141cd366b16318a2e525025271e2948),(162,p 0x10a0e69b358b18c51529281a2948),(161,p 0x10a0e69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step151798 : Forces 17 181 18 [1,3,9,0,16,6,15,11,0,10,14,0,8,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step151799 : Forces 17 181 18 [1,3,9,17,16,6,15,11,0,10,14,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step170847 : Forces 17 181 19 [1,3,9,0,16,6,15,11,17,10,14,0,8,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step170848 : Forces 17 181 19 [1,3,9,18,16,6,15,11,17,10,14,0,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step170849 : Forces 17 181 19 [1,3,9,0,16,6,15,11,17,10,14,18,8,0,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step170850 : Forces 17 181 19 [1,3,9,0,16,6,15,11,17,10,14,0,8,18,5,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step151800 : Forces 17 181 18 [1,3,9,0,16,6,15,11,17,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step170847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170849⟩, True.intro⟩, step170850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151801 : Forces 17 181 18 [1,3,9,0,16,6,15,11,0,10,14,17,8,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0x10a0e690730839641ca366a502d2716930a49488e41872083902),(535,p 0x42839a41cc20e5992d2814938a49878c41862083102),(893,p 0xe7384a52)] ?_
  decide +kernel

theorem step151802 : Forces 17 181 18 [1,3,9,0,16,6,15,11,0,10,14,0,8,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step122985 : Forces 17 181 17 [1,3,9,0,16,6,15,11,0,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step151798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151800⟩, True.intro⟩, True.intro⟩, step151801⟩, True.intro⟩, step151802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122986 : Forces 17 181 17 [1,3,9,0,0,6,15,11,16,10,14,0,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step122987 : Forces 17 181 17 [1,3,9,0,0,6,15,11,0,10,14,16,8,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step122988 : Forces 17 181 17 [1,3,9,0,0,6,15,11,0,10,14,0,8,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step97907 : Forces 17 181 16 [1,3,9,0,0,6,15,11,0,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step122983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122984⟩, step122985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122986⟩, True.intro⟩, True.intro⟩, step122987⟩, True.intro⟩, step122988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122989 : Forces 17 181 17 [1,3,9,0,0,6,0,11,15,10,14,0,8,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step122990 : Forces 17 181 17 [1,3,9,16,0,6,0,11,15,10,14,0,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step122991 : Forces 17 181 17 [1,3,9,0,16,6,0,11,15,10,14,0,8,0,5,2] [] Required := by
  refine priced 9997 [(204,p 0x2141cd428316398a1ac48c620b94730939478c41862083102),(612,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(1225,p 0xe73839ce)] ?_
  decide +kernel

theorem step151803 : Forces 17 181 18 [1,3,9,0,0,6,16,11,15,10,14,0,8,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step151804 : Forces 17 181 18 [1,3,9,17,0,6,16,11,15,10,14,0,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step151805 : Forces 17 181 18 [1,3,9,0,17,6,16,11,15,10,14,0,8,0,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step151806 : Forces 17 181 18 [1,3,9,0,0,6,16,11,15,10,14,17,8,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step151807 : Forces 17 181 18 [1,3,9,0,0,6,16,11,15,10,14,0,8,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step122992 : Forces 17 181 17 [1,3,9,0,0,6,16,11,15,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step151803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151804⟩, step151805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151806⟩, True.intro⟩, step151807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122993 : Forces 17 181 17 [1,3,9,0,0,6,0,11,15,10,14,16,8,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step122994 : Forces 17 181 17 [1,3,9,0,0,6,0,11,15,10,14,0,8,16,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step97908 : Forces 17 181 16 [1,3,9,0,0,6,0,11,15,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step122989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122990⟩, step122991⟩, True.intro⟩, step122992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122993⟩, True.intro⟩, step122994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97909 : Forces 17 181 16 [1,3,9,0,0,6,0,11,0,10,14,15,8,0,5,2] [] Required := by
  refine priced 10002 [(211,p 0x42839a41cc20e58e728d98941728e62678c41862083102),(105,p 0x42839a41cc20e58e728c98941728e62278c41862083102),(316,p 0x42839a41cc20e58e728c98941528e62278c41862083102),(105,p 0x2141cd20e61072cc98941528e62278c41862083102),(105,p 0x84f734a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step97910 : Forces 17 181 16 [1,3,9,0,0,6,0,11,0,10,14,0,8,15,5,2] [] Required := by
  refine priced 10000 [(476,p 0x109ec58d628c96941524e62268c41862083102),(714,p 0x6cc62ca92941120e61a48841842082102),(715,p 0x1b318b2a4a504483986922106),(952,p 0x94a4294a)] ?_
  decide +kernel

theorem step78119 : Forces 17 181 15 [1,3,9,0,0,6,0,11,0,10,14,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step97904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97905⟩, step97906⟩, True.intro⟩, step97907⟩, True.intro⟩, step97908⟩, True.intro⟩, True.intro⟩, step97909⟩, True.intro⟩, step97910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78120 : Forces 17 181 15 [1,3,9,0,0,6,0,11,0,10,0,14,8,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0x850734839884e5a8d96941528e62678c41862083102),(334,p 0x850734839874d5a8c96941528e62268c41862083102),(333,p 0x85073473986cc5a8b94941320e61e58841842082102)] ?_
  decide +kernel

theorem step78121 : Forces 17 181 15 [1,3,9,0,0,6,0,11,0,10,0,0,8,14,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2174d5a8c96941524e62268c41862083102),(555,p 0x1b64b5a8a94941120e61a48841842082102),(556,p 0x6d92d6a2a4a504483986922106),(555,p 0x192d6b12948739c314a)] ?_
  decide +kernel

theorem step61719 : Forces 17 181 14 [1,3,9,0,0,6,0,11,0,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step78114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78115⟩, step78116⟩, True.intro⟩, step78117⟩, True.intro⟩, step78118⟩, True.intro⟩, step78119⟩, step78120⟩, True.intro⟩, step78121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39044 : Forces 17 181 13 [1,3,9,0,0,6,0,11,0,10,0,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step61719
  decide +kernel

theorem step19970 : Forces 17 181 12 [1,3,9,0,0,6,0,11,0,10,0,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step39044
  decide +kernel

theorem step19971 : Forces 17 181 12 [1,3,9,0,0,6,0,0,11,10,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x10a0e6a184d5a86ad25d528e62678c41862083102),(277,p 0x10a0e69b6cc5a85ad255320e61e58841842082102),(278,p 0x10a0e69b64b5a85ad255320e61e58841842082102)] ?_
  decide +kernel

theorem step19972 : Forces 17 181 12 [1,3,9,0,0,6,0,0,0,10,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(60,p 0x10a0e6a1418b20c51b6572ce62a88e41872083902),(119,p 0x10a0e6a1418b1cc51b5d728e62678c41862083102),(148,p 0x10a0e6a1418b1ac5195d528e62278c41862083102),(149,p 0x10a0e6a1398b1ac5195d528e62278c41862083102),(714,p 0x10a0e69b358b18c51755120e61e58841842082102),(477,p 0x1344739c294a),(119,p 0x4210)] ?_
  decide +kernel

theorem step19973 : Forces 17 181 12 [1,3,9,0,0,6,0,0,0,10,0,11,8,0,5,2] [] Required := by
  refine priced 10001 [(76,p 0x10a0e6907310a0b51b65728e62a88e41872083902),(153,p 0x10a0e6907310a0b51b65728e62678c41862083102),(382,p 0x10a0e690730e9ab5195d528e62278c41862083102),(229,p 0x10a0e690730d9ab51755320e61e68841842082102),(76,p 0x10a0e690730d98b51755320e61e58841842082102),(458,p 0x9a239ce),(153,p 0x2239ce)] ?_
  decide +kernel

theorem step19974 : Forces 17 181 12 [1,3,9,0,0,6,0,0,0,10,0,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64d11ce7162108)] ?_
  decide +kernel

theorem step8279 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step19966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19967⟩, step19968⟩, True.intro⟩, step19969⟩, step19970⟩, step19971⟩, True.intro⟩, step19972⟩, step19973⟩, True.intro⟩, step19974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8280 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,0,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(52,p 0x2141cd42831685b6572ce62688e41872083902),(156,p 0x2141cd42831675b5d728e62678c41862083102),(261,p 0x2141cd4283166d95d728e62678c41862083102),(104,p 0x2141cd4283166d95d528e62278c41862083102),(104,p 0x2141cd366b1665755320e61e58841842082102),(365,p 0x2141cd366b165d755120e61e58841842082102),(52,p 0x294a2239ce),(104,p 0xa5284210)] ?_
  decide +kernel

theorem step8281 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,0,0,10,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e6216db5d528e62278c41862083102),(1,p 0x39ce2a9a239ce)] ?_
  decide +kernel

theorem step8282 : Forces 17 181 11 [1,3,9,0,0,6,0,0,0,0,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(136,p 0x8616d965728e62678c41862083102),(137,p 0x8616d95d728e62278c41862083102),(409,p 0x85d6d95d524e62278c41852082902),(273,p 0x6d965755320e61e58841842082102),(136,p 0x6595d54511ce61a2108),(454,p 0x195d54d11ce7162108)] ?_
  decide +kernel

theorem step3256 : Forces 17 181 10 [1,3,9,0,0,6,0,0,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step8273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8274⟩, step8275⟩, True.intro⟩, step8276⟩, step8277⟩, step8278⟩, step8279⟩, step8280⟩, step8281⟩, True.intro⟩, step8282⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
