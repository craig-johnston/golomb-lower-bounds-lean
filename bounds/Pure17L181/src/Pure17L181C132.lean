import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17231 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step17232 : Forces 17 181 12 [1,3,11,0,0,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step34698 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step34699 : Forces 17 181 13 [1,3,12,11,0,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step34700 : Forces 17 181 13 [1,3,0,11,12,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(133,p 0x42835884e5a8cb2620e54931441883c618830c2),(667,p 0x42835874d5a8cae520e4c8314398834518828c2),(133,p 0x3e735864c5a8caa520e44731431882c518828c2),(134,p 0x35ad325ad455121071e318a1c318818c2)] ?_
  decide +kernel

theorem step74924 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step74925 : Forces 17 181 15 [1,3,14,11,0,12,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad465729071283111ca40c51852882942),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step74926 : Forces 17 181 15 [1,3,0,11,14,12,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(100,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(85,p 0x10a0d61d356a32b94838a418420a34618830c2),(600,p 0x10a0d61d356a32b948389418420a34518828c2),(85,p 0x10a0d61b316a32b948389418420a34518828c2),(157,p 0x64b5a8aa2420e24318818c2)] ?_
  decide +kernel

theorem step118574 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,0,5,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118575 : Forces 17 181 17 [1,3,16,11,0,12,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0d61b316a325250292712930f1ca40a51852882942),(1333,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step118576 : Forces 17 181 17 [1,3,0,11,16,12,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118577 : Forces 17 181 17 [1,3,0,11,0,12,10,14,16,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(364,p 0x8506b109cb50c5a462d02d6722414834618830c2),(545,p 0x2141ac3662d431691e39482c518828c2),(727,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step118578 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,16,5,0,7,6,2] [] Required := by
  refine priced 10008 [(541,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(90,p 0x42835835ab2e525025271a294824418820c2),(270,p 0x94a418c6)] ?_
  decide +kernel

theorem step118579 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,9,0,5,16,7,6,2] [] Required := by
  refine collision 5 8 11 16 36 ?_
  decide +kernel

theorem step93921 : Forces 17 181 16 [1,3,0,11,0,12,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step118574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118575⟩, True.intro⟩, step118576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118577⟩, True.intro⟩, step118578⟩, True.intro⟩, step118579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74927 : Forces 17 181 15 [1,3,0,11,0,12,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93921
  decide +kernel

theorem step74928 : Forces 17 181 15 [1,3,0,11,0,12,10,0,14,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(261,p 0x2141ac4282d4356932620e2d062641483c718838c2),(456,p 0x2141ac3662d431692a520e25061e39482c518828c2),(162,p 0x2141ac3662d431692a520e25061e31482c418820c2),(228,p 0x62d644841c294a1c318818c2),(163,p 0x842018c6)] ?_
  decide +kernel

theorem step74929 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,14,5,0,7,6,2] [] Required := by
  refine priced 10000 [(220,p 0x2141ac20d5906a8db2620e2d062a41483c718838c2),(318,p 0x2141ac20d5906a8cb25a0e29062241483c618830c2),(195,p 0x84e6b0baa420e21061a294824418820c2),(465,p 0x548420294a1c318818c2)] ?_
  decide +kernel

theorem step74930 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,9,0,5,14,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step58421 : Forces 17 181 14 [1,3,0,11,0,12,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74925⟩, True.intro⟩, step74926⟩, True.intro⟩, True.intro⟩, step74927⟩, step74928⟩, True.intro⟩, step74929⟩, True.intro⟩, step74930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34701 : Forces 17 181 13 [1,3,0,11,0,12,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58421
  decide +kernel

theorem step34702 : Forces 17 181 13 [1,3,0,11,0,0,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(208,p 0x42835884e5a8c98940b49caa2414834618830c2),(625,p 0x42835874c5a8c96940a49c9a239482c518828c2),(104,p 0x3e735864c5a8a94940949c89a294824418820c2),(105,p 0x1d35ac3262d45494a089a294824418820c2),(208,p 0x62d625291e294a1c318818c2),(208,p 0x318c)] ?_
  decide +kernel

theorem step34703 : Forces 17 181 13 [1,3,0,11,0,0,10,0,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step34704 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,12,5,0,7,6,2] [] Required := by
  refine priced 137 [(4,p 0x42835841ab20d51b64c41caa641483c718838c2),(2,p 0x42835841ab20d51b64c41caa2414834618830c2),(2,p 0x42835841ab1cd51964c41caa2394834618830c2),(4,p 0x6b5a55121071e294a24318818c2),(3,p 0x1ad69321081a294a1c318818c2),(4,p 0x990840529418c6)] ?_
  decide +kernel

theorem step34705 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step17233 : Forces 17 181 12 [1,3,0,11,0,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step34698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34699⟩, True.intro⟩, step34700⟩, step34701⟩, True.intro⟩, step34702⟩, step34703⟩, True.intro⟩, step34704⟩, True.intro⟩, step34705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17234 : Forces 17 181 12 [1,3,0,0,11,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10005 [(294,p 0x8506b10a0b51b64c41ca9462913c718838c2),(61,p 0x8506b0e9ab5195ca41c990628f2c518828c2),(60,p 0x8506b0d98b5195ca41c990628f2c518828c2),(61,p 0x8506b0d98b5195ca41c990628d2c518828c2),(345,p 0x8506b0d98b51954a41c890628d2c518828c2),(142,p 0x35ad325ad455121070e63091c318818c2),(141,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step34706 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step34707 : Forces 17 181 13 [1,3,12,0,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step74931 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step74932 : Forces 17 181 15 [1,3,14,12,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad465729071283111ca40c51852882942),(1,p 0x2d6b264210)] ?_
  decide +kernel

theorem step74933 : Forces 17 181 15 [1,3,0,12,14,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(100,p 0x2141ac4282d46d9310716830a4144a083c718838c2),(85,p 0x10a0d61d356a32b94838a418420a34618830c2),(600,p 0x10a0d61d356a32b948389418420a34518828c2),(85,p 0x10a0d61b316a32b948389418420a34518828c2),(157,p 0x64b5a8aa2420e24318818c2)] ?_
  decide +kernel

theorem step118580 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,0,5,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118581 : Forces 17 181 17 [1,3,16,12,0,11,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0d61b316a325250292712930f1ca40a51852882942),(1333,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step118582 : Forces 17 181 17 [1,3,0,12,16,11,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step149322 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,0,5,0,7,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step149323 : Forces 17 181 18 [1,3,17,12,0,11,10,14,16,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step149324 : Forces 17 181 18 [1,3,0,12,17,11,10,14,16,9,0,5,0,7,6,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step149325 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,17,5,0,7,6,2] [] Required := by
  refine priced 9993 [(519,p 0x10a0d6106ac835435a92641483c718838c2),(130,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step149326 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,0,5,17,7,6,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step118583 : Forces 17 181 17 [1,3,0,12,0,11,10,14,16,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step149322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149323⟩, True.intro⟩, step149324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149325⟩, True.intro⟩, step149326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118584 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,16,5,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step118585 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,0,5,16,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step93922 : Forces 17 181 16 [1,3,0,12,0,11,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step118580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118581⟩, True.intro⟩, step118582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118583⟩, True.intro⟩, step118584⟩, True.intro⟩, step118585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74934 : Forces 17 181 15 [1,3,0,12,0,11,10,14,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93922
  decide +kernel

theorem step74935 : Forces 17 181 15 [1,3,0,12,0,11,10,0,14,9,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(286,p 0x2141ac4282d4356932620e2d062641483c718838c2),(428,p 0x2141ac3662d431692a520e25061e39482c518828c2),(143,p 0x2141ac3662d431692a520e25061e31482c418820c2),(143,p 0x18b588420294a1c318818c2),(429,p 0x842018c6)] ?_
  decide +kernel

theorem step74936 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,14,5,0,7,6,2] [] Required := by
  refine priced 10000 [(220,p 0x2141ac20d5906a8db2620e2d062a41483c718838c2),(318,p 0x2141ac20d5906a8cb25a0e29062241483c618830c2),(195,p 0x84e6b0baa420e21061a294824418820c2),(465,p 0x548420294a1c318818c2)] ?_
  decide +kernel

theorem step74937 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step58422 : Forces 17 181 14 [1,3,0,12,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74932⟩, True.intro⟩, step74933⟩, True.intro⟩, True.intro⟩, step74934⟩, step74935⟩, True.intro⟩, step74936⟩, True.intro⟩, step74937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34708 : Forces 17 181 13 [1,3,0,12,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58422
  decide +kernel

theorem step34709 : Forces 17 181 13 [1,3,0,0,12,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 40 [(1,p 0x4283588505a8db2620e29061482913c718838c2),(2,p 0x42835874d5a8cae520e250610828f34518828c2),(1,p 0x1ad68b5ac99084091c318818c2),(2,p 0x4c842018c6)] ?_
  decide +kernel

theorem step74938 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74939 : Forces 17 181 15 [1,3,14,0,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x10a0d619316a2a525025271e58841842082102),(1111,p 0xd6b462d625291a2108),(3334,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118586 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,0,5,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118587 : Forces 17 181 17 [1,3,16,14,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118588 : Forces 17 181 17 [1,3,0,14,16,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118589 : Forces 17 181 17 [1,3,0,14,0,11,10,12,16,9,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(323,p 0x42835874d5a862d231682239482c518828c2),(645,p 0x42835874c5a862d22d682239482c518828c2),(322,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step118590 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,16,5,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step118591 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,0,5,16,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step93923 : Forces 17 181 16 [1,3,0,14,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step118586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118587⟩, True.intro⟩, step118588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118589⟩, True.intro⟩, step118590⟩, True.intro⟩, step118591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74940 : Forces 17 181 15 [1,3,0,14,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93923
  decide +kernel

theorem step74941 : Forces 17 181 15 [1,3,0,0,14,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9997 [(174,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(244,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(70,p 0x10a0d61b316a325a50292714930f2c518828c2),(313,p 0x8506b0c98b517292814938d2c418820c2),(906,p 0x18c6)] ?_
  decide +kernel

theorem step74942 : Forces 17 181 15 [1,3,0,0,0,11,10,12,14,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(182,p 0x10a0d621396a18b48c5a062ce4d134618830c2),(485,p 0x8506b0d98b50c5a45ad044f2c518828c2),(181,p 0x4283586cc5a862d244d24418820c2),(182,p 0x42835864c5a862d23cd24418820c2),(425,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step74943 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,14,5,0,7,6,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(1282,p 0xd6b44a522c91c318818c2),(1538,p 0x2108)] ?_
  decide +kernel

theorem step74944 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step58423 : Forces 17 181 14 [1,3,0,0,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74939⟩, step74940⟩, step74941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74942⟩, True.intro⟩, step74943⟩, True.intro⟩, step74944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34710 : Forces 17 181 13 [1,3,0,0,0,11,10,12,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58423
  decide +kernel

theorem step34711 : Forces 17 181 13 [1,3,0,0,0,11,10,0,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34712 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step34713 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step17235 : Forces 17 181 12 [1,3,0,0,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step34706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34707⟩, step34708⟩, step34709⟩, True.intro⟩, True.intro⟩, step34710⟩, step34711⟩, True.intro⟩, step34712⟩, True.intro⟩, step34713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34714 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step34715 : Forces 17 181 13 [1,3,12,0,0,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step34716 : Forces 17 181 13 [1,3,0,12,0,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(208,p 0x42835884e5a8c98940b49caa2414834618830c2),(625,p 0x42835874c5a8c96940a49c9a239482c518828c2),(104,p 0x3e735864c5a8a94940949c89a294824418820c2),(105,p 0x1d35ac3262d45494a089a294824418820c2),(208,p 0x62d625291e294a1c318818c2),(208,p 0x318c)] ?_
  decide +kernel

theorem step34717 : Forces 17 181 13 [1,3,0,0,12,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9997 [(190,p 0x4283588505a8d98940c49ca9462913c718838c2),(286,p 0x42835874d5a8c96940a49c990628f34518828c2),(95,p 0x42835874d5a8c96940a49c990628d2c518828c2),(191,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(95,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(191,p 0x62d625290c63091c318818c2),(285,p 0x631818c6)] ?_
  decide +kernel

theorem step74945 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74946 : Forces 17 181 15 [1,3,14,0,0,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x10a0d619316a2a525025271e58841842082102),(1111,p 0xd6b462d625291a2108),(3334,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step74947 : Forces 17 181 15 [1,3,0,14,0,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(205,p 0x2141ac4272d464c4a05a4e292622414834618830c2),(51,p 0x2141ac3a6ad464b4a0524e29262239482c518828c2),(565,p 0x2141ac3a62d464b4a0524e25262239482c518828c2),(153,p 0x109cd619316a2a525025271e294824418820c2),(359,p 0x18b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step74948 : Forces 17 181 15 [1,3,0,0,14,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 101 [(3,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(4,p 0x10a0d61d356a325a50292714930f2c518828c2),(1,p 0x10a0d61b316a325250292712930f2c518828c2),(11,p 0x18c6)] ?_
  decide +kernel

theorem step74949 : Forces 17 181 15 [1,3,0,0,0,12,10,11,14,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(182,p 0x10a0d621396a18b48c5a062ce4d134618830c2),(485,p 0x8506b0d98b50c5a45ad044f2c518828c2),(181,p 0x4283586cc5a862d244d24418820c2),(182,p 0x42835864c5a862d23cd24418820c2),(425,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step74950 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,14,5,0,7,6,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(1282,p 0xd6b44a522c91c318818c2),(1538,p 0x2108)] ?_
  decide +kernel

theorem step74951 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58424 : Forces 17 181 14 [1,3,0,0,0,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74946⟩, step74947⟩, step74948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74949⟩, True.intro⟩, step74950⟩, True.intro⟩, step74951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34718 : Forces 17 181 13 [1,3,0,0,0,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58424
  decide +kernel

theorem step34719 : Forces 17 181 13 [1,3,0,0,0,0,10,11,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34720 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step34721 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step17236 : Forces 17 181 12 [1,3,0,0,0,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step34714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34715⟩, step34716⟩, step34717⟩, step34718⟩, True.intro⟩, True.intro⟩, step34719⟩, True.intro⟩, step34720⟩, True.intro⟩, step34721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17237 : Forces 17 181 12 [1,3,0,0,0,0,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(207,p 0x8506b10a0b50e5a4c9883975513c718838c2),(148,p 0x8506b0e9ab50c5a4b94839344f2c518828c2),(103,p 0x8506b0d98b50c5a4b94839344f2c518828c2),(89,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(59,p 0x8506b0d98b50c5a4b9483933cd2c518828c2),(192,p 0x8506b0d98b50c5a4a9483933cd2c518828c2),(73,p 0x8506b0d98b50c5a4a9483933cd2c418820c2),(311,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step17238 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 10007 [(519,p 0x8506b0835641aa36c98839545134618830c2),(296,p 0x1b35ac2a990838f34b24418820c2),(592,p 0x35ad2a890838f3491c318818c2),(74,p 0x26890838d2c91c318818c2)] ?_
  decide +kernel

theorem step17239 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step6763 : Forces 17 181 11 [1,3,0,0,0,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step17231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17232⟩, step17233⟩, step17234⟩, step17235⟩, True.intro⟩, step17236⟩, step17237⟩, True.intro⟩, step17238⟩, True.intro⟩, step17239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17240 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step17241 : Forces 17 181 12 [1,3,11,0,0,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step17242 : Forces 17 181 12 [1,3,0,11,0,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(325,p 0x8506b109cb51931282eaa2414834618830c2),(162,p 0x8506b0e9ab5192d282a9a2394834518828c2),(260,p 0x8506b0d98b5192d282a9a239482c518828c2),(130,p 0x7ce6b0c98b51529282689a294824418820c2),(227,p 0x74d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step17243 : Forces 17 181 12 [1,3,0,0,11,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(146,p 0x8506b109cb51931282ea92629134618830c2),(293,p 0x8506b109cb51931282aa92628f34618830c2),(43,p 0x8506b0e9ab51931282a990628f34518828c2),(132,p 0x8506b0e98b5192d282a990628f2c518828c2),(44,p 0x8506b0e98b5192d282a990628d2c518828c2),(44,p 0x8506b0e98b51929282a990628d2c518828c2),(87,p 0x8506b0d98b51929282a990628d2c518828c2),(44,p 0x8506b0d98b51929282a890628d2c518828c2),(380,p 0x16b5894a488c63091c318818c2)] ?_
  decide +kernel

theorem step34722 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step34723 : Forces 17 181 13 [1,3,12,0,0,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step34724 : Forces 17 181 13 [1,3,0,12,0,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9997 [(714,p 0x42835884e5a8c98941528e622414834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step34725 : Forces 17 181 13 [1,3,0,0,12,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9997 [(42,p 0x4283588505a8d98941928e61472913c718838c2),(168,p 0x42835884e5a8c98941528e612729134618830c2),(336,p 0x42835884e5a8c98941528e612728f34618830c2),(168,p 0x42835874d5a8c98941528e612728f34618830c2),(42,p 0x4283586cc5a8c94941524e610728d2c518828c2),(168,p 0x94a439ce1c318818c2),(421,p 0x739c18c6)] ?_
  decide +kernel

theorem step74952 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74953 : Forces 17 181 15 [1,3,14,0,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x10a0d619316a2a525025271e58841842082102),(1111,p 0xd6b462d625291a2108),(3334,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118592 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,0,5,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118593 : Forces 17 181 17 [1,3,16,14,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118594 : Forces 17 181 17 [1,3,0,14,16,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118595 : Forces 17 181 17 [1,3,0,14,0,11,12,10,16,9,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(323,p 0x42835874d5a862d231682239482c518828c2),(645,p 0x42835874c5a862d22d682239482c518828c2),(322,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step118596 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,16,5,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(357,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(595,p 0x1ad68a4a4294a1c318818c2),(120,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step118597 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,9,0,5,16,7,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step93924 : Forces 17 181 16 [1,3,0,14,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step118592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118593⟩, True.intro⟩, step118594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118595⟩, True.intro⟩, step118596⟩, True.intro⟩, step118597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74954 : Forces 17 181 15 [1,3,0,14,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93924
  decide +kernel

theorem step74955 : Forces 17 181 15 [1,3,0,0,14,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(180,p 0x10a0d61b316a325250292712930f2c518828c2),(90,p 0x10a0d61b316a325250292712930d2c418820c2),(1261,p 0x18c6)] ?_
  decide +kernel

theorem step74956 : Forces 17 181 15 [1,3,0,0,0,11,12,10,14,9,0,5,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step74957 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step74958 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,9,0,5,14,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step58425 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74953⟩, step74954⟩, step74955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74956⟩, True.intro⟩, step74957⟩, True.intro⟩, step74958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34726 : Forces 17 181 13 [1,3,0,0,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58425
  decide +kernel

theorem step34727 : Forces 17 181 13 [1,3,0,0,0,11,0,10,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(233,p 0x4283587cd5a862d231682a51cc44f34618830c2),(232,p 0x42835874c5a862d231682a51cc44f34518828c2),(465,p 0x42835874c5a862d231682a51cc44d2c518828c2),(233,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step34728 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,12,5,0,7,6,2] [] Required := by
  refine priced 10003 [(139,p 0x42835841ab20d51b31283259cc4d13c618830c2),(52,p 0x42835841ab20d51b31283259cc4d134618830c2),(121,p 0x42835841ab1ed51931282e51cc4d134618830c2),(18,p 0x42835841ab1ed51931282e51cc45134618830c2),(312,p 0x42835841ab1ad51931282e51cc44f34618830c2),(156,p 0xd9ad61525282241cc34b24418820c2),(104,p 0x1ad6894a441ce2c91c318818c2),(199,p 0x1ad6894a439ce2c91c318818c2),(105,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step34729 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step17244 : Forces 17 181 12 [1,3,0,0,0,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step34722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34723⟩, step34724⟩, step34725⟩, True.intro⟩, step34726⟩, True.intro⟩, step34727⟩, True.intro⟩, step34728⟩, True.intro⟩, step34729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34730 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step34731 : Forces 17 181 13 [1,3,12,0,0,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step34732 : Forces 17 181 13 [1,3,0,12,0,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(208,p 0x42835884e5a8c98940b49caa2414834618830c2),(625,p 0x42835874c5a8c96940a49c9a239482c518828c2),(104,p 0x3e735864c5a8a94940949c89a294824418820c2),(105,p 0x1d35ac3262d45494a089a294824418820c2),(208,p 0x62d625291e294a1c318818c2),(208,p 0x318c)] ?_
  decide +kernel

theorem step34733 : Forces 17 181 13 [1,3,0,0,12,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9997 [(190,p 0x4283588505a8d98940c49ca9462913c718838c2),(286,p 0x42835874d5a8c96940a49c990628f34518828c2),(95,p 0x42835874d5a8c96940a49c990628d2c518828c2),(191,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(95,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(191,p 0x62d625290c63091c318818c2),(285,p 0x631818c6)] ?_
  decide +kernel

theorem step74959 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,0,5,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74960 : Forces 17 181 15 [1,3,14,0,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x10a0d619316a2a525025271e58841842082102),(1111,p 0xd6b462d625291a2108),(3334,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118598 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,0,5,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118599 : Forces 17 181 17 [1,3,16,14,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118600 : Forces 17 181 17 [1,3,0,14,16,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118601 : Forces 17 181 17 [1,3,0,14,0,12,11,10,16,9,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(323,p 0x42835874d5a862d231682239482c518828c2),(645,p 0x42835874c5a862d22d682239482c518828c2),(322,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step118602 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,16,5,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step118603 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,9,0,5,16,7,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step93925 : Forces 17 181 16 [1,3,0,14,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step118598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118599⟩, True.intro⟩, step118600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118601⟩, True.intro⟩, step118602⟩, True.intro⟩, step118603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74961 : Forces 17 181 15 [1,3,0,14,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93925
  decide +kernel

theorem step74962 : Forces 17 181 15 [1,3,0,0,14,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(180,p 0x10a0d61b316a325250292712930f2c518828c2),(90,p 0x10a0d61b316a325250292712930d2c418820c2),(1261,p 0x18c6)] ?_
  decide +kernel

theorem step74963 : Forces 17 181 15 [1,3,0,0,0,12,11,10,14,9,0,5,0,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step74964 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step74965 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,9,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58426 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74960⟩, step74961⟩, step74962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74963⟩, True.intro⟩, step74964⟩, True.intro⟩, step74965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34734 : Forces 17 181 13 [1,3,0,0,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58426
  decide +kernel

theorem step34735 : Forces 17 181 13 [1,3,0,0,0,0,11,10,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34736 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step34737 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step17245 : Forces 17 181 12 [1,3,0,0,0,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step34730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34731⟩, step34732⟩, step34733⟩, step34734⟩, True.intro⟩, True.intro⟩, step34735⟩, True.intro⟩, step34736⟩, True.intro⟩, step34737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17246 : Forces 17 181 12 [1,3,0,0,0,0,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(357,p 0x8506b109ab50c5a462d05d54cf34618830c2),(179,p 0x8506b0e9ab50c5a462d055544f34518828c2),(178,p 0x8506b0d98b50c5a45ad055344d2c518828c2),(179,p 0x8506b0c98b50c5a45ad05533cd2c418820c2),(357,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step17247 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 9997 [(58,p 0x8506b0835641aa3662506554cf34618830c2),(347,p 0x8506b0835635aa3262505d54cf34618830c2),(57,p 0x8506b0835635aa3262505d544f34518828c2),(232,p 0x8506b0735635aa325a5055344f34518828c2),(57,p 0x8506b0735635aa325a5055344f2c518828c2),(578,p 0xd6b44a523cd2c91c318818c2),(289,p 0x3c63182108)] ?_
  decide +kernel

theorem step17248 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step6764 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step17240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17241⟩, step17242⟩, step17243⟩, step17244⟩, step17245⟩, True.intro⟩, step17246⟩, True.intro⟩, step17247⟩, True.intro⟩, step17248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6765 : Forces 17 181 11 [1,3,0,0,0,0,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 1000003 [(5935,p 0x10a0d621416a1cb4996575513c718838c2),(8902,p 0x10a0d621416a1cb4996555513c718838c2),(14837,p 0x10a0d621356a18b4995d54cf34618830c2),(14836,p 0x10a0d61f356a18b49955544f34618830c2),(5935,p 0x10a0d61b316a18b4975533cf2c518828c2),(38576,p 0x10a0d619316a18b4955513cd2c418820c2),(32641,p 0x16b5913cd2c91c318818c2)] ?_
  decide +kernel

theorem step6766 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 10 12 13 16 15 ?_
  decide +kernel

theorem step6767 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 11 13 13 16 15 ?_
  decide +kernel

theorem step2894 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine priced 10001 [(21,p 0x2141ac20d5a16d96574d134618830c2),(85,p 0x2141ac20d59d6595d54cf34618830c2),(234,p 0x2141ac20d59b6595d54cf34618830c2),(106,p 0x2141ac20d59b6595d544f34618830c2),(191,p 0x2141ac20d59b6575d544f34618830c2),(85,p 0x2141ac20d59b6575d344f2c518828c2),(64,p 0x1ad6994d144f2c91c318818c2),(63,p 0x1ad6974d13cd2c91c318818c2),(319,p 0x1ad6954d13cd2c91c318818c2),(63,p 0x154d13cd2c91c318818c2),(64,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step2895 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x85b6595d54cf34618830c2),(4,p 0x85b6575d544f34618830c2),(12,p 0x75b65755344f34518828c2),(8,p 0x6595d54d13cb24418820c2),(4,p 0x65755144f3491c318818c2),(2,p 0x5d54d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step301 : Forces 17 181 6 [1,3,0,0,0,0,0,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(50,p 0x430a0e6a18616d75d54d13c718838c2),(28,p 0x430a0e6a185d6d75d54cf3c718838c2),(285,p 0x430a0e6a185d6d75d54cf34618830c2),(248,p 0x430a0e6a16db5d755344d34518828c2),(66,p 0x430a0e6a16db5d555144d2c518828c2),(4,p 0x430a0e69d6db5d54d13cd2c518828c2),(78,p 0x430a0e69b6d95d54d13cb24418820c2),(219,p 0x430a0e69b6d75d54d13cb24418820c2),(78,p 0x430a0e69b6d75d54513cb24418820c2),(12,p 0x430a0e69b5d755144f3491c318818c2),(5,p 0x84e738baa9a279a294a1c318818c2),(37,p 0xf7bc5294)] ?_
  decide +kernel

theorem step605 : Forces 17 181 7 [1,3,0,0,0,0,0,0,0,0,0,0,0,5,0,2] [6] Required := by
  refine priced 282 [(4,p 0x4283dc86185b6595d54cf34618830c2),(4,p 0x4283dc86185b6575d544f34618830c2),(12,p 0x4283dc86175b65755344f34518828c2),(8,p 0x4283dc85b6595d54d13cb24418820c2),(4,p 0x4283dc6d965755144f3491c318818c2),(2,p 0x4283dc6d95d54d13cd2c91c318818c2),(17,p 0x83de)] ?_
  decide +kernel

theorem step606 : Forces 17 181 7 [1,3,6,0,0,0,0,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10003 [(136,p 0x2141ee430c2db2caeaa678c41862083102),(137,p 0x2141ee430c2db2baeaa278c41862083102),(409,p 0x2141ee430badb2baa9a278c41852082902),(273,p 0x2141ee42db2caeaa689e58841842082102),(136,p 0x2141ee36cb2baa8a279a2108),(454,p 0x2141ee36caeaa689e6962108)] ?_
  decide +kernel

theorem step607 : Forces 17 181 7 [1,3,0,6,0,0,0,0,0,0,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(83,p 0x2141ee430c30b6caeba641483c718838c2),(84,p 0x2141ee430c2eb2caeaa2414834618830c2),(41,p 0x2141ee430c2db2caeaa2414834618830c2),(167,p 0x2141ee430c2db2baeaa2414834618830c2),(42,p 0x2141ee430c2db2baeaa2394834618830c2),(62,p 0x2141ee430bacb2baa99e39482c518828c2),(229,p 0x2141ee430b6cb2baa99e39482c518828c2),(146,p 0x2141ee42eb2caeaa689e314824418820c2),(21,p 0x2141ee42db2caeaa689a314824418820c2),(21,p 0x2141ee42db2caeaa289a314824418820c2),(21,p 0x2141ee42db2cae9a289a294824418820c2),(146,p 0x2141ee3acb2baa9a2796294824418820c2)] ?_
  decide +kernel

end Pure17L181
