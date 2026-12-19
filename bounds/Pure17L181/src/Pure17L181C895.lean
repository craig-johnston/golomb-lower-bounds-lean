import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step51977 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51978 : Forces 17 181 13 [1,3,12,0,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86975 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step86976 : Forces 17 181 15 [1,3,14,12,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step86977 : Forces 17 181 15 [1,3,0,12,14,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0x2141ac4272d4659310714830941442083c718838c2),(445,p 0x10a0d61d356a32b948389418420a34518828c2),(222,p 0x10a0d61b316a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134657 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159429 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159430 : Forces 17 181 18 [1,3,16,12,17,11,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 28 ?_
  decide +kernel

theorem step159431 : Forces 17 181 18 [1,3,16,12,0,11,10,14,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 31 ?_
  decide +kernel

theorem step159432 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159433 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134658 : Forces 17 181 17 [1,3,16,12,0,11,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159431⟩, True.intro⟩, step159432⟩, True.intro⟩, step159433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134659 : Forces 17 181 17 [1,3,0,12,16,11,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159434 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159435 : Forces 17 181 18 [1,3,17,12,0,11,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159436 : Forces 17 181 18 [1,3,0,12,17,11,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step173008 : Forces 17 181 19 [1,3,0,12,0,11,10,14,16,9,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173009 : Forces 17 181 19 [1,3,18,12,0,11,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 30 ?_
  decide +kernel

theorem step173010 : Forces 17 181 19 [1,3,0,12,18,11,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step173011 : Forces 17 181 19 [1,3,0,12,0,11,10,14,16,9,17,6,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step159437 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173009⟩, True.intro⟩, step173010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159438 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134660 : Forces 17 181 17 [1,3,0,12,0,11,10,14,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159435⟩, True.intro⟩, step159436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159437⟩, True.intro⟩, step159438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159439 : Forces 17 181 18 [1,3,0,12,0,11,10,14,0,9,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159440 : Forces 17 181 18 [1,3,17,12,0,11,10,14,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159441 : Forces 17 181 18 [1,3,0,12,17,11,10,14,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x42835841ab20d519312818938b498524a3c718838c2),(334,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2)] ?_
  decide +kernel

theorem step159442 : Forces 17 181 18 [1,3,0,12,0,11,10,14,17,9,16,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 12 31 ?_
  decide +kernel

theorem step159443 : Forces 17 181 18 [1,3,0,12,0,11,10,14,0,9,16,6,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step134661 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159440⟩, True.intro⟩, step159441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134662 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step106862 : Forces 17 181 16 [1,3,0,12,0,11,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134658⟩, True.intro⟩, step134659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134660⟩, True.intro⟩, step134661⟩, True.intro⟩, step134662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86978 : Forces 17 181 15 [1,3,0,12,0,11,10,14,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106862
  decide +kernel

theorem step134663 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134664 : Forces 17 181 17 [1,3,16,12,0,11,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(769,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(385,p 0x2141ac3262d431692a4a0e21061e3148),(1154,p 0x18b588420294a)] ?_
  decide +kernel

theorem step134665 : Forces 17 181 17 [1,3,0,12,16,11,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(282,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(57,p 0x8506b0e9ab50c5a4c94838a418420a34618830c2),(508,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(170,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step159444 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159445 : Forces 17 181 18 [1,3,17,12,0,11,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159446 : Forces 17 181 18 [1,3,0,12,17,11,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step159447 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step159448 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134666 : Forces 17 181 17 [1,3,0,12,0,11,10,16,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159445⟩, True.intro⟩, step159446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159447⟩, True.intro⟩, step159448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159449 : Forces 17 181 18 [1,3,0,12,0,11,10,0,14,9,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step159450 : Forces 17 181 18 [1,3,17,12,0,11,10,0,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159451 : Forces 17 181 18 [1,3,0,12,17,11,10,0,14,9,16,6,0,8,5,2] [] Required := by
  refine priced 10001 [(417,p 0x8506b0835641aa1ad499310714830941442083c718838c2),(208,p 0x42835841ab1cd5192d0714830941442083c718838c2),(208,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step159452 : Forces 17 181 18 [1,3,0,12,0,11,10,17,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 12 31 ?_
  decide +kernel

theorem step159453 : Forces 17 181 18 [1,3,0,12,0,11,10,0,14,9,16,6,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step134667 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159450⟩, True.intro⟩, step159451⟩, True.intro⟩, True.intro⟩, step159452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134668 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,9,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106863 : Forces 17 181 16 [1,3,0,12,0,11,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134664⟩, True.intro⟩, step134665⟩, True.intro⟩, True.intro⟩, step134666⟩, True.intro⟩, True.intro⟩, step134667⟩, True.intro⟩, step134668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86979 : Forces 17 181 15 [1,3,0,12,0,11,10,0,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106863
  decide +kernel

theorem step86980 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8db2620e29062241483c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step86981 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step71184 : Forces 17 181 14 [1,3,0,12,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86976⟩, True.intro⟩, step86977⟩, True.intro⟩, True.intro⟩, step86978⟩, step86979⟩, True.intro⟩, step86980⟩, True.intro⟩, step86981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51979 : Forces 17 181 13 [1,3,0,12,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71184
  decide +kernel

theorem step51980 : Forces 17 181 13 [1,3,0,0,12,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x4283588505a8db2620e29061482913c718838c2),(371,p 0x4283586cc5a8caa520e250610828d2c518828c2),(370,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step86982 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86983 : Forces 17 181 15 [1,3,14,0,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134669 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134670 : Forces 17 181 17 [1,3,16,14,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134671 : Forces 17 181 17 [1,3,0,14,16,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 61 [(2,p 0x8506b109cb519312816938a4984a4a3c718838c2),(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159454 : Forces 17 181 18 [1,3,0,14,0,11,10,12,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159455 : Forces 17 181 18 [1,3,17,14,0,11,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159456 : Forces 17 181 18 [1,3,0,14,17,11,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step173012 : Forces 17 181 19 [1,3,0,14,0,11,10,12,16,9,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173013 : Forces 17 181 19 [1,3,18,14,0,11,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 32 ?_
  decide +kernel

theorem step173014 : Forces 17 181 19 [1,3,0,14,18,11,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step173015 : Forces 17 181 19 [1,3,0,14,0,11,10,12,16,9,17,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159457 : Forces 17 181 18 [1,3,0,14,0,11,10,12,16,9,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173013⟩, True.intro⟩, step173014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159458 : Forces 17 181 18 [1,3,0,14,0,11,10,12,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134672 : Forces 17 181 17 [1,3,0,14,0,11,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159455⟩, True.intro⟩, step159456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159457⟩, True.intro⟩, step159458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134673 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134674 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step106864 : Forces 17 181 16 [1,3,0,14,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134670⟩, True.intro⟩, step134671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134672⟩, True.intro⟩, step134673⟩, True.intro⟩, step134674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86984 : Forces 17 181 15 [1,3,0,14,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106864
  decide +kernel

theorem step134675 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159459 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159460 : Forces 17 181 18 [1,3,16,17,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step173016 : Forces 17 181 19 [1,3,16,0,14,11,10,12,17,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173017 : Forces 17 181 19 [1,3,16,18,14,11,10,12,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 38 ?_
  decide +kernel

theorem step173018 : Forces 17 181 19 [1,3,16,0,14,11,10,12,17,9,18,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step173019 : Forces 17 181 19 [1,3,16,0,14,11,10,12,17,9,0,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159461 : Forces 17 181 18 [1,3,16,0,14,11,10,12,17,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173018⟩, True.intro⟩, step173019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159462 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,9,17,6,0,8,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step159463 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step134676 : Forces 17 181 17 [1,3,16,0,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159461⟩, True.intro⟩, step159462⟩, True.intro⟩, step159463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134677 : Forces 17 181 17 [1,3,0,16,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 61 [(2,p 0x8506b109cb519312816938a4984a4a3c718838c2),(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134678 : Forces 17 181 17 [1,3,0,0,14,11,10,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step134679 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step134680 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step106865 : Forces 17 181 16 [1,3,0,0,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134676⟩, step134677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134678⟩, True.intro⟩, step134679⟩, True.intro⟩, step134680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86985 : Forces 17 181 15 [1,3,0,0,14,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106865
  decide +kernel

theorem step86986 : Forces 17 181 15 [1,3,0,0,0,11,10,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step86987 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(99,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(98,p 0x2141ac20d58e6a8c98940b49c524c4cf34618830c2),(296,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(98,p 0x2141ac20d58d6a8c98940b49c524c44f34618830c2),(99,p 0x2141ac20d58d6a8c98940a49c524c44f34518828c2),(640,p 0xd6b44a522c91c318818c2),(493,p 0x2108)] ?_
  decide +kernel

theorem step86988 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step71185 : Forces 17 181 14 [1,3,0,0,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86983⟩, step86984⟩, step86985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86986⟩, True.intro⟩, step86987⟩, True.intro⟩, step86988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51981 : Forces 17 181 13 [1,3,0,0,0,11,10,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71185
  decide +kernel

theorem step51982 : Forces 17 181 13 [1,3,0,0,0,11,10,0,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step51983 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step51984 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step28500 : Forces 17 181 12 [1,3,0,0,0,11,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51978⟩, step51979⟩, step51980⟩, True.intro⟩, True.intro⟩, step51981⟩, step51982⟩, True.intro⟩, step51983⟩, True.intro⟩, step51984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51985 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51986 : Forces 17 181 13 [1,3,12,0,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86989 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step86990 : Forces 17 181 15 [1,3,14,12,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(263,p 0x2141ac3a6ad464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d464a4a0524e4cf18a40a51852882942),(263,p 0x2141ac3662d45ca4a04a4e44f18a40a51852882942),(264,p 0x2141ac3662d45494a089a2948),(2894,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step86991 : Forces 17 181 15 [1,3,0,12,14,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134681 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159464 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159465 : Forces 17 181 18 [1,3,16,12,17,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step159466 : Forces 17 181 18 [1,3,16,12,0,14,10,11,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step159467 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159468 : Forces 17 181 18 [1,3,16,12,0,14,10,11,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134682 : Forces 17 181 17 [1,3,16,12,0,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159466⟩, True.intro⟩, step159467⟩, True.intro⟩, step159468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134683 : Forces 17 181 17 [1,3,0,12,16,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134684 : Forces 17 181 17 [1,3,0,12,0,14,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(354,p 0x42835874d5a862d231682239482c518828c2),(619,p 0x4283586cc5a862d22d682239482c518828c2),(89,p 0x2139ac3262d42d691a294824418820c2),(708,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step159469 : Forces 17 181 18 [1,3,0,12,0,14,10,11,0,9,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159470 : Forces 17 181 18 [1,3,17,12,0,14,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step159471 : Forces 17 181 18 [1,3,0,12,17,14,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 31 ?_
  decide +kernel

theorem step159472 : Forces 17 181 18 [1,3,0,12,0,14,10,11,17,9,16,6,0,8,5,2] [] Required := by
  refine priced 14 [(1,p 0x8506b0835639aa22414834618830c2)] ?_
  decide +kernel

theorem step159473 : Forces 17 181 18 [1,3,0,12,0,14,10,11,0,9,16,6,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step134685 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159470⟩, True.intro⟩, step159471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134686 : Forces 17 181 17 [1,3,0,12,0,14,10,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106866 : Forces 17 181 16 [1,3,0,12,0,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134682⟩, True.intro⟩, step134683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134684⟩, True.intro⟩, step134685⟩, True.intro⟩, step134686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86992 : Forces 17 181 15 [1,3,0,12,0,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106866
  decide +kernel

theorem step86993 : Forces 17 181 15 [1,3,0,12,0,0,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86994 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(348,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(78,p 0x2141ac20d58e6a8c98940b49caa2394834618830c2),(232,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(233,p 0x6b5a5494a0796294824418820c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step86995 : Forces 17 181 15 [1,3,0,12,0,0,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step71186 : Forces 17 181 14 [1,3,0,12,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86990⟩, True.intro⟩, step86991⟩, step86992⟩, True.intro⟩, True.intro⟩, step86993⟩, True.intro⟩, step86994⟩, True.intro⟩, step86995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51987 : Forces 17 181 13 [1,3,0,12,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71186
  decide +kernel

theorem step86996 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step86997 : Forces 17 181 15 [1,3,14,0,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(556,p 0x2141ac3662d464a4a0524e44831468a41852082902),(555,p 0x2141ac3662d45ca4a0524e44831458a41842082102),(1667,p 0x2d6b1294863182108),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86998 : Forces 17 181 15 [1,3,0,14,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134687 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159474 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159475 : Forces 17 181 18 [1,3,16,17,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step159476 : Forces 17 181 18 [1,3,16,0,12,14,10,11,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step159477 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step159478 : Forces 17 181 18 [1,3,16,0,12,14,10,11,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step134688 : Forces 17 181 17 [1,3,16,0,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159476⟩, True.intro⟩, step159477⟩, True.intro⟩, step159478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134689 : Forces 17 181 17 [1,3,0,16,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 61 [(2,p 0x8506b109cb519312816938a4984a4a3c718838c2),(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134690 : Forces 17 181 17 [1,3,0,0,12,14,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step134691 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 10004 [(76,p 0x10a0d6106ac83546cc4a0624e29261492913c718838c2),(458,p 0x10a0d6106ac835464c4a0624e29261492913c718838c2),(77,p 0x10a0d6106ac835464c4a05a4e292612928f2c518828c2),(152,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step134692 : Forces 17 181 17 [1,3,0,0,12,14,10,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106867 : Forces 17 181 16 [1,3,0,0,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134688⟩, step134689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134690⟩, True.intro⟩, step134691⟩, True.intro⟩, step134692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86999 : Forces 17 181 15 [1,3,0,0,12,14,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106867
  decide +kernel

theorem step87000 : Forces 17 181 15 [1,3,0,0,12,0,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(170,p 0x2141ac4282d4356918b40c59ca9462913c618830c2),(256,p 0x10a0d61b316a18b48c5a0990628f2c518828c2),(510,p 0x8506b0d98b50c5a4990628d2c518828c2),(213,p 0x6b5a64b5a878c62891c318818c2),(85,p 0x192d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step87001 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(110,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(439,p 0x2141ac20d5906a8d98940c49ca9262913c618830c2),(220,p 0x6b5a29290c63091c318818c2),(440,p 0x6b5a25290c63091c318818c2),(220,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step87002 : Forces 17 181 15 [1,3,0,0,12,0,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71187 : Forces 17 181 14 [1,3,0,0,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86997⟩, step86998⟩, True.intro⟩, step86999⟩, True.intro⟩, True.intro⟩, step87000⟩, True.intro⟩, step87001⟩, True.intro⟩, step87002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51988 : Forces 17 181 13 [1,3,0,0,12,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71187
  decide +kernel

theorem step87003 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step87004 : Forces 17 181 15 [1,3,14,0,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134693 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134694 : Forces 17 181 17 [1,3,16,14,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134695 : Forces 17 181 17 [1,3,0,14,16,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 61 [(2,p 0x8506b109cb519312816938a4984a4a3c718838c2),(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159479 : Forces 17 181 18 [1,3,0,14,0,12,10,11,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159480 : Forces 17 181 18 [1,3,17,14,0,12,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step159481 : Forces 17 181 18 [1,3,0,14,17,12,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step159482 : Forces 17 181 18 [1,3,0,14,0,12,10,11,16,9,17,6,0,8,5,2] [] Required := by
  refine priced 9996 [(615,p 0x8506b0835639aa26414834618830c2),(154,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step159483 : Forces 17 181 18 [1,3,0,14,0,12,10,11,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134696 : Forces 17 181 17 [1,3,0,14,0,12,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159480⟩, True.intro⟩, step159481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159482⟩, True.intro⟩, step159483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134697 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134698 : Forces 17 181 17 [1,3,0,14,0,12,10,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106868 : Forces 17 181 16 [1,3,0,14,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134694⟩, True.intro⟩, step134695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134696⟩, True.intro⟩, step134697⟩, True.intro⟩, step134698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87005 : Forces 17 181 15 [1,3,0,14,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106868
  decide +kernel

theorem step134699 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159484 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159485 : Forces 17 181 18 [1,3,16,17,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step159486 : Forces 17 181 18 [1,3,16,0,14,12,10,11,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step159487 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step159488 : Forces 17 181 18 [1,3,16,0,14,12,10,11,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step134700 : Forces 17 181 17 [1,3,16,0,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159486⟩, True.intro⟩, step159487⟩, True.intro⟩, step159488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134701 : Forces 17 181 17 [1,3,0,16,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 61 [(2,p 0x8506b109cb519312816938a4984a4a3c718838c2),(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134702 : Forces 17 181 17 [1,3,0,0,14,12,10,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step134703 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134704 : Forces 17 181 17 [1,3,0,0,14,12,10,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106869 : Forces 17 181 16 [1,3,0,0,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134700⟩, step134701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134702⟩, True.intro⟩, step134703⟩, True.intro⟩, step134704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87006 : Forces 17 181 15 [1,3,0,0,14,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106869
  decide +kernel

theorem step87007 : Forces 17 181 15 [1,3,0,0,0,12,10,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step87008 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(99,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(98,p 0x2141ac20d58e6a8c98940b49c524c4cf34618830c2),(296,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(98,p 0x2141ac20d58d6a8c98940b49c524c44f34618830c2),(99,p 0x2141ac20d58d6a8c98940a49c524c44f34518828c2),(640,p 0xd6b44a522c91c318818c2),(493,p 0x2108)] ?_
  decide +kernel

theorem step87009 : Forces 17 181 15 [1,3,0,0,0,12,10,11,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71188 : Forces 17 181 14 [1,3,0,0,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87004⟩, step87005⟩, step87006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87007⟩, True.intro⟩, step87008⟩, True.intro⟩, step87009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51989 : Forces 17 181 13 [1,3,0,0,0,12,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71188
  decide +kernel

theorem step51990 : Forces 17 181 13 [1,3,0,0,0,0,10,11,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step51991 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step51992 : Forces 17 181 13 [1,3,0,0,0,0,10,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step28501 : Forces 17 181 12 [1,3,0,0,0,0,10,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51986⟩, step51987⟩, step51988⟩, step51989⟩, True.intro⟩, True.intro⟩, step51990⟩, True.intro⟩, step51991⟩, True.intro⟩, step51992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51993 : Forces 17 181 13 [1,3,0,0,0,0,10,0,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step51994 : Forces 17 181 13 [1,3,12,0,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51995 : Forces 17 181 13 [1,3,0,12,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step51996 : Forces 17 181 13 [1,3,0,0,12,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(280,p 0x4283588505a872d264c41ca9462913c718838c2),(32,p 0x42835874d5a862d25ca41c990628f2c518828c2),(93,p 0x42835874c5a862d25ca41c990628f2c518828c2),(31,p 0x42835874c5a862d25ca41c990628d2c518828c2),(358,p 0x4283586cc5a862d254a41c990628d2c518828c2),(16,p 0x4283586cc5a862d254a41c88e628d2c518828c2),(343,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step87010 : Forces 17 181 15 [1,3,0,0,0,12,10,0,11,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step87011 : Forces 17 181 15 [1,3,14,0,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d431692a520e25061e68a41852082902),(1,p 0xd6b462d62108162108),(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step87012 : Forces 17 181 15 [1,3,0,14,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10007 [(152,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(696,p 0x2141ac3662d431692e520e25061e39482c518828c2),(31,p 0x2141ac3662d431692a520e21061e314824418820c2),(91,p 0x2141ac3262d431692a4a0e21061e314824418820c2),(242,p 0x18b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134705 : Forces 17 181 17 [1,3,0,0,14,12,10,0,11,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step134706 : Forces 17 181 17 [1,3,16,0,14,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step134707 : Forces 17 181 17 [1,3,0,16,14,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(282,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(57,p 0x8506b0e9ab50c5a4c94838a418420a34618830c2),(508,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(170,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step134708 : Forces 17 181 17 [1,3,0,0,14,12,10,16,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step134709 : Forces 17 181 17 [1,3,0,0,14,12,10,0,11,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134710 : Forces 17 181 17 [1,3,0,0,14,12,10,0,11,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106870 : Forces 17 181 16 [1,3,0,0,14,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134706⟩, step134707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134708⟩, True.intro⟩, True.intro⟩, step134709⟩, True.intro⟩, step134710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87013 : Forces 17 181 15 [1,3,0,0,14,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106870
  decide +kernel

theorem step87014 : Forces 17 181 15 [1,3,0,0,0,12,10,14,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step87015 : Forces 17 181 15 [1,3,0,0,0,12,10,0,11,9,14,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step87016 : Forces 17 181 15 [1,3,0,0,0,12,10,0,11,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71189 : Forces 17 181 14 [1,3,0,0,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step87010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87011⟩, step87012⟩, step87013⟩, True.intro⟩, True.intro⟩, step87014⟩, True.intro⟩, True.intro⟩, step87015⟩, True.intro⟩, step87016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51997 : Forces 17 181 13 [1,3,0,0,0,12,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71189
  decide +kernel

theorem step51998 : Forces 17 181 13 [1,3,0,0,0,0,10,12,11,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step51999 : Forces 17 181 13 [1,3,0,0,0,0,10,0,11,9,12,6,0,8,5,2] [] Required := by
  refine priced 10001 [(189,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(70,p 0x42835841ab20d50d6a4c9883954d13c718838c2),(190,p 0x42835841ab20d50d6a4c9883954cf3c618830c2),(50,p 0x2141ac20d58d6a8c96839344f2c518828c2),(89,p 0x2141ac1cd58d6a8c96839344f2c518828c2),(50,p 0x2141ac1cd58d6a8c9483933cf2c518828c2),(648,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step52000 : Forces 17 181 13 [1,3,0,0,0,0,10,0,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step28502 : Forces 17 181 12 [1,3,0,0,0,0,10,0,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51994⟩, step51995⟩, step51996⟩, step51997⟩, True.intro⟩, step51998⟩, True.intro⟩, True.intro⟩, step51999⟩, True.intro⟩, step52000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28503 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,11,6,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa36c9883974d13c718838c2),(1,p 0x8506b0835635aa32c94839344f2c518828c2),(2,p 0x35ad2a890838f2c91c318818c2),(1,p 0xd6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step28504 : Forces 17 181 12 [1,3,0,0,0,0,10,0,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
