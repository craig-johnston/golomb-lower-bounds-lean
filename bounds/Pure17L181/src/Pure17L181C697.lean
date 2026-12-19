import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46880 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step46881 : Forces 17 181 13 [1,3,12,0,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step67559 : Forces 17 181 14 [1,3,0,12,0,10,11,0,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67560 : Forces 17 181 14 [1,3,13,12,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67561 : Forces 17 181 14 [1,3,0,12,13,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 61 [(1,p 0x2141ac4282d46d9310716830a41442083c718838c2),(3,p 0x10a0d61d356a32b94838a418420a34618830c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step104036 : Forces 17 181 16 [1,3,0,12,0,10,11,13,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104037 : Forces 17 181 16 [1,3,15,12,0,10,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b0c98b51529281e3148),(1,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step104038 : Forces 17 181 16 [1,3,0,12,15,10,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step104039 : Forces 17 181 16 [1,3,0,12,0,10,11,13,15,6,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step104040 : Forces 17 181 16 [1,3,0,12,0,10,11,13,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step104041 : Forces 17 181 16 [1,3,0,12,0,10,11,13,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step83035 : Forces 17 181 15 [1,3,0,12,0,10,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104037⟩, True.intro⟩, step104038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104039⟩, True.intro⟩, step104040⟩, True.intro⟩, step104041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67562 : Forces 17 181 14 [1,3,0,12,0,10,11,13,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83035
  decide +kernel

theorem step104042 : Forces 17 181 16 [1,3,0,12,0,10,11,0,13,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104043 : Forces 17 181 16 [1,3,15,12,0,10,11,0,13,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step104044 : Forces 17 181 16 [1,3,0,12,15,10,11,0,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0x10a0d621416a1cb499310716830a41442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(1,p 0x8506b0e9ab50c5a4b948389418420a34618830c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step104045 : Forces 17 181 16 [1,3,0,12,0,10,11,15,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(145,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(725,p 0x4283586cc5a862d22d681e39482c518828c2),(144,p 0x213dac3262d431691e314824418820c2),(435,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step104046 : Forces 17 181 16 [1,3,0,12,0,10,11,0,13,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step104047 : Forces 17 181 16 [1,3,0,12,0,10,11,0,13,6,0,8,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step83036 : Forces 17 181 15 [1,3,0,12,0,10,11,0,13,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104043⟩, True.intro⟩, step104044⟩, True.intro⟩, True.intro⟩, step104045⟩, True.intro⟩, True.intro⟩, step104046⟩, True.intro⟩, step104047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67563 : Forces 17 181 14 [1,3,0,12,0,10,11,0,13,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83036
  decide +kernel

theorem step67564 : Forces 17 181 14 [1,3,0,12,0,10,11,0,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67565 : Forces 17 181 14 [1,3,0,12,0,10,11,0,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46882 : Forces 17 181 13 [1,3,0,12,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67560⟩, True.intro⟩, step67561⟩, True.intro⟩, True.intro⟩, step67562⟩, step67563⟩, True.intro⟩, step67564⟩, True.intro⟩, step67565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46883 : Forces 17 181 13 [1,3,0,0,12,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step67566 : Forces 17 181 14 [1,3,0,0,0,10,11,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67567 : Forces 17 181 14 [1,3,13,0,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step104048 : Forces 17 181 16 [1,3,0,13,0,10,11,12,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104049 : Forces 17 181 16 [1,3,15,13,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x84e6b0c98b51529281e3148),(1053,p 0x74d6b0c98b51529281a2948),(263,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step104050 : Forces 17 181 16 [1,3,0,13,15,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step104051 : Forces 17 181 16 [1,3,0,13,0,10,11,12,15,6,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step104052 : Forces 17 181 16 [1,3,0,13,0,10,11,12,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step104053 : Forces 17 181 16 [1,3,0,13,0,10,11,12,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step83037 : Forces 17 181 15 [1,3,0,13,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104049⟩, True.intro⟩, step104050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104051⟩, True.intro⟩, step104052⟩, True.intro⟩, step104053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67568 : Forces 17 181 14 [1,3,0,13,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83037
  decide +kernel

theorem step67569 : Forces 17 181 14 [1,3,0,0,13,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step67570 : Forces 17 181 14 [1,3,0,0,0,10,11,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d61d356a18b48c5a05ace44f34518828c2),(454,p 0x8506b0d9ab50c5a45ad044f2c518828c2),(455,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step67571 : Forces 17 181 14 [1,3,0,0,0,10,11,12,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67572 : Forces 17 181 14 [1,3,0,0,0,10,11,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46884 : Forces 17 181 13 [1,3,0,0,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67567⟩, step67568⟩, step67569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67570⟩, True.intro⟩, step67571⟩, True.intro⟩, step67572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67573 : Forces 17 181 14 [1,3,0,0,0,10,11,0,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67574 : Forces 17 181 14 [1,3,13,0,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step104054 : Forces 17 181 16 [1,3,0,13,0,10,11,0,12,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104055 : Forces 17 181 16 [1,3,15,13,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step104056 : Forces 17 181 16 [1,3,0,13,15,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 49 [(1,p 0x10a0d621416a1cb499310716830a41442083c718838c2),(1,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(1,p 0x8506b0e9ab50c5a4b948389418420a34618830c2),(1,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step104057 : Forces 17 181 16 [1,3,0,13,0,10,11,15,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(145,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(725,p 0x4283586cc5a862d22d681e39482c518828c2),(144,p 0x213dac3262d431691e314824418820c2),(435,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step104058 : Forces 17 181 16 [1,3,0,13,0,10,11,0,12,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step104059 : Forces 17 181 16 [1,3,0,13,0,10,11,0,12,6,0,8,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step83038 : Forces 17 181 15 [1,3,0,13,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104055⟩, True.intro⟩, step104056⟩, True.intro⟩, True.intro⟩, step104057⟩, True.intro⟩, True.intro⟩, step104058⟩, True.intro⟩, step104059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67575 : Forces 17 181 14 [1,3,0,13,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83038
  decide +kernel

theorem step67576 : Forces 17 181 14 [1,3,0,0,13,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(296,p 0x2141ac4282d4356932620e2d061482913c718838c2),(65,p 0x2141ac366ad431692e520e290610828f2c518828c2),(296,p 0x2141ac366ad431692a520e250610828f2c518828c2),(65,p 0x2141ac3662d431692a520e250610828f2c518828c2),(33,p 0x10a0d619316a16b495250710830d24418820c2),(509,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step67577 : Forces 17 181 14 [1,3,0,0,0,10,11,13,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d61d356a18b48c5a05ace44f34518828c2),(454,p 0x8506b0d9ab50c5a45ad044f2c518828c2),(455,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step67578 : Forces 17 181 14 [1,3,0,0,0,10,11,0,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67579 : Forces 17 181 14 [1,3,0,0,0,10,11,0,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step46885 : Forces 17 181 13 [1,3,0,0,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67574⟩, step67575⟩, step67576⟩, True.intro⟩, True.intro⟩, step67577⟩, True.intro⟩, True.intro⟩, step67578⟩, True.intro⟩, step67579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46886 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10007 [(31,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(309,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(30,p 0x42835841ab20d51b64c41c5a0c4513c618830c2),(155,p 0x42835841ab20d51964b41c520c4513c618830c2),(31,p 0x42835841ab20d51964b41c520c44f34618830c2),(123,p 0xd6b4aa2420e2c91c318818c2),(463,p 0x35ad2a42102c91c318818c2),(123,p 0x35ad2642102c91c318818c2),(340,p 0x84202108)] ?_
  decide +kernel

theorem step46887 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step25389 : Forces 17 181 12 [1,3,0,0,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46881⟩, step46882⟩, step46883⟩, True.intro⟩, True.intro⟩, step46884⟩, step46885⟩, True.intro⟩, step46886⟩, True.intro⟩, step46887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46888 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step46889 : Forces 17 181 13 [1,3,12,0,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step67580 : Forces 17 181 14 [1,3,0,12,0,10,0,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67581 : Forces 17 181 14 [1,3,13,12,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67582 : Forces 17 181 14 [1,3,0,12,13,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step104060 : Forces 17 181 16 [1,3,0,12,0,10,13,11,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104061 : Forces 17 181 16 [1,3,15,12,0,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x84e6b0c98b51529281e3148),(1053,p 0x74d6b0c98b51529281a2948),(263,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step104062 : Forces 17 181 16 [1,3,0,12,15,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step104063 : Forces 17 181 16 [1,3,0,12,0,10,13,11,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step104064 : Forces 17 181 16 [1,3,0,12,0,10,13,11,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step104065 : Forces 17 181 16 [1,3,0,12,0,10,13,11,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step83039 : Forces 17 181 15 [1,3,0,12,0,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104061⟩, True.intro⟩, step104062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104063⟩, True.intro⟩, step104064⟩, True.intro⟩, step104065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67583 : Forces 17 181 14 [1,3,0,12,0,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83039
  decide +kernel

theorem step67584 : Forces 17 181 14 [1,3,0,12,0,10,0,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(676,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(270,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(135,p 0xd6b4c96b5111ce61a294824418820c2)] ?_
  decide +kernel

theorem step67585 : Forces 17 181 14 [1,3,0,12,0,10,0,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(430,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(215,p 0x35ad2a4a50447398314a24418820c2),(108,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67586 : Forces 17 181 14 [1,3,0,12,0,10,0,11,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step46890 : Forces 17 181 13 [1,3,0,12,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67581⟩, True.intro⟩, step67582⟩, True.intro⟩, step67583⟩, True.intro⟩, step67584⟩, True.intro⟩, step67585⟩, True.intro⟩, step67586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67587 : Forces 17 181 14 [1,3,0,0,12,10,0,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67588 : Forces 17 181 14 [1,3,13,0,12,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67589 : Forces 17 181 14 [1,3,0,13,12,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step104066 : Forces 17 181 16 [1,3,0,0,12,10,13,11,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157052 : Forces 17 181 18 [1,3,15,0,12,10,13,11,0,6,0,8,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157053 : Forces 17 181 18 [1,3,15,17,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 4 4 7 35 ?_
  decide +kernel

theorem step157054 : Forces 17 181 18 [1,3,15,0,12,10,13,11,17,6,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157055 : Forces 17 181 18 [1,3,15,0,12,10,13,11,0,6,17,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157056 : Forces 17 181 18 [1,3,15,0,12,10,13,11,0,6,0,8,17,9,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step131048 : Forces 17 181 17 [1,3,15,0,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step157052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157054⟩, True.intro⟩, step157055⟩, True.intro⟩, step157056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104067 : Forces 17 181 16 [1,3,15,0,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step131048
  decide +kernel

theorem step104068 : Forces 17 181 16 [1,3,0,15,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step104069 : Forces 17 181 16 [1,3,0,0,12,10,13,11,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x2141ac3a6ad4316916b40f34518828c2),(217,p 0xd6b4c96b5091c318818c2)] ?_
  decide +kernel

theorem step104070 : Forces 17 181 16 [1,3,0,0,12,10,13,11,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step104071 : Forces 17 181 16 [1,3,0,0,12,10,13,11,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step83040 : Forces 17 181 15 [1,3,0,0,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104067⟩, step104068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104069⟩, True.intro⟩, step104070⟩, True.intro⟩, step104071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67590 : Forces 17 181 14 [1,3,0,0,12,10,13,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83040
  decide +kernel

theorem step67591 : Forces 17 181 14 [1,3,0,0,12,10,0,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(180,p 0x2141ac4282d4356918b41728e614728f34618830c2),(451,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(180,p 0x2141ac366ad4316916b41524e610728d2c518828c2),(180,p 0x6b5a2d6b0e73891c318818c2),(270,p 0x739c18c6)] ?_
  decide +kernel

theorem step67592 : Forces 17 181 14 [1,3,0,0,12,10,0,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step67593 : Forces 17 181 14 [1,3,0,0,12,10,0,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step46891 : Forces 17 181 13 [1,3,0,0,12,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67588⟩, step67589⟩, True.intro⟩, True.intro⟩, step67590⟩, True.intro⟩, step67591⟩, True.intro⟩, step67592⟩, True.intro⟩, step67593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67594 : Forces 17 181 14 [1,3,0,0,0,10,12,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67595 : Forces 17 181 14 [1,3,13,0,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step104072 : Forces 17 181 16 [1,3,0,13,0,10,12,11,0,6,0,8,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step104073 : Forces 17 181 16 [1,3,15,13,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x84e6b0c98b51529281e3148),(1053,p 0x74d6b0c98b51529281a2948),(263,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step104074 : Forces 17 181 16 [1,3,0,13,15,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(191,p 0x10a0d621416a326250312716930a4944a4844818840c2),(32,p 0x8506b109ab519312816938a4984a4a34618830c2),(64,p 0x42835874d5a8c96940a49c524c34618830c2),(477,p 0x42835874d5a8c96940a49c4a4c34518828c2),(64,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step104075 : Forces 17 181 16 [1,3,0,13,0,10,12,11,15,6,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x4283586cd5a862d231682239482c518828c2),(1,p 0x4283586cd5a862d22d682239482c518828c2),(1,p 0xe9ad619316a1a294824418820c2)] ?_
  decide +kernel

theorem step104076 : Forces 17 181 16 [1,3,0,13,0,10,12,11,0,6,15,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step104077 : Forces 17 181 16 [1,3,0,13,0,10,12,11,0,6,0,8,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step83041 : Forces 17 181 15 [1,3,0,13,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step104072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104073⟩, True.intro⟩, step104074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104075⟩, True.intro⟩, step104076⟩, True.intro⟩, step104077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67596 : Forces 17 181 14 [1,3,0,13,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step83041
  decide +kernel

theorem step67597 : Forces 17 181 14 [1,3,0,0,13,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step67598 : Forces 17 181 14 [1,3,0,0,0,10,12,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d61d356a18b48c5a05ace44f34518828c2),(454,p 0x8506b0d9ab50c5a45ad044f2c518828c2),(455,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step67599 : Forces 17 181 14 [1,3,0,0,0,10,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a8d98940c49c5a4c4d13c618830c2),(1053,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step67600 : Forces 17 181 14 [1,3,0,0,0,10,12,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step46892 : Forces 17 181 13 [1,3,0,0,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67595⟩, step67596⟩, step67597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67598⟩, True.intro⟩, step67599⟩, True.intro⟩, step67600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46893 : Forces 17 181 13 [1,3,0,0,0,10,0,11,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9997 [(317,p 0x42835874d5a862d231682a51cc44f34518828c2),(318,p 0x42835874d5a862d231682a51cc44d34518828c2),(317,p 0x4283586cc5a862d231682a51cc44d34518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46894 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(301,p 0x42835841ab20d51931283259cc4d134618830c2),(50,p 0x42835841ab1cd51931282e51cc45134618830c2),(251,p 0x42835841ab1ad51931282e51cc44f34618830c2),(50,p 0x42835841ab1ad51931282a49cc44f34618830c2),(150,p 0xe9ad61529282241cc34b24418820c2),(125,p 0x1ad6894a439ce2c91c318818c2),(301,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46895 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25390 : Forces 17 181 12 [1,3,0,0,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46889⟩, step46890⟩, step46891⟩, True.intro⟩, step46892⟩, True.intro⟩, step46893⟩, True.intro⟩, step46894⟩, True.intro⟩, step46895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46896 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step46897 : Forces 17 181 13 [1,3,12,0,0,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46898 : Forces 17 181 13 [1,3,0,12,0,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(45,p 0x4283588505a872d26592ce62a41483c718838c2),(112,p 0x42835884e5a86ad265728e622394834618830c2),(100,p 0x42835874d5a862d265528e622394834618830c2),(615,p 0x4283586cc5a862d25d524e61e39482c518828c2),(146,p 0x42735864c5a862d255320e61e314824418820c2),(123,p 0xc96b5113c7398294a1c318818c2)] ?_
  decide +kernel

theorem step46899 : Forces 17 181 13 [1,3,0,0,12,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9998 [(67,p 0x4283588505a872d265928e61472913c718838c2),(252,p 0x42835884e5a86ad265528e612728f34618830c2),(285,p 0x42835874d5a862d265528e612728f34618830c2),(134,p 0x42835874d5a862d25d528e610728f34518828c2),(403,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step67601 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67602 : Forces 17 181 14 [1,3,13,0,0,10,12,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step67603 : Forces 17 181 14 [1,3,0,13,0,10,12,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(175,p 0x2141ac4282d4396932620e2d062a41483c718838c2),(351,p 0x2141ac3662d431692e520e25061e39482c518828c2),(176,p 0x2141ac3662d431692a520e25061e39482c518828c2),(351,p 0x2139ac3262d431692a4a0e21061e314824418820c2),(175,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step67604 : Forces 17 181 14 [1,3,0,0,13,10,12,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(296,p 0x2141ac4282d4356932620e2d061482913c718838c2),(65,p 0x2141ac366ad431692e520e290610828f2c518828c2),(296,p 0x2141ac366ad431692a520e250610828f2c518828c2),(65,p 0x2141ac3662d431692a520e250610828f2c518828c2),(33,p 0x10a0d619316a16b495250710830d24418820c2),(509,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step67605 : Forces 17 181 14 [1,3,0,0,0,10,12,13,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d61d356a18b48c5a05ace44f34518828c2),(454,p 0x8506b0d9ab50c5a45ad044f2c518828c2),(455,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step67606 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,6,13,8,0,9,5,2] [] Required := by
  refine priced 9999 [(192,p 0x2141ac20d5906a883526cc41c620c4d13c618830c2),(385,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(961,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step67607 : Forces 17 181 14 [1,3,0,0,0,10,12,0,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step46900 : Forces 17 181 13 [1,3,0,0,0,10,12,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step67601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67602⟩, step67603⟩, step67604⟩, True.intro⟩, True.intro⟩, step67605⟩, True.intro⟩, True.intro⟩, step67606⟩, True.intro⟩, step67607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46901 : Forces 17 181 13 [1,3,0,0,0,10,0,12,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9997 [(317,p 0x42835874d5a862d231682a51cc44f34518828c2),(318,p 0x42835874d5a862d231682a51cc44d34518828c2),(317,p 0x4283586cc5a862d231682a51cc44d34518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46902 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,6,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835841ab20d5106a4db261cc4d13c618830c2),(385,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(577,p 0xd6b489e39cc2c91c318818c2),(384,p 0x35ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step46903 : Forces 17 181 13 [1,3,0,0,0,10,0,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step25391 : Forces 17 181 12 [1,3,0,0,0,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step46896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46897⟩, step46898⟩, step46899⟩, True.intro⟩, step46900⟩, step46901⟩, True.intro⟩, True.intro⟩, step46902⟩, True.intro⟩, step46903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25392 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 9998 [(284,p 0x8506b0835641aa32cae51cc4d134618830c2),(71,p 0x8506b0835641aa32cae51cc45134618830c2),(283,p 0x8506b0835635aa32cae51cc44f34618830c2),(284,p 0x35ad2a8a239cc3491c318818c2),(355,p 0x35ad2a89e39cc2c91c318818c2),(141,p 0x9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step25393 : Forces 17 181 12 [1,3,0,0,0,10,0,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
