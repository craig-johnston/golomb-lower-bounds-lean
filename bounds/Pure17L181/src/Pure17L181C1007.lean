import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88970 : Forces 17 181 15 [1,3,0,0,0,9,10,0,8,0,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step88971 : Forces 17 181 15 [1,3,14,0,0,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2e52942108162108)] ?_
  decide +kernel

theorem step110634 : Forces 17 181 16 [1,3,0,14,0,9,10,0,8,0,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110635 : Forces 17 181 16 [1,3,15,14,0,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step110636 : Forces 17 181 16 [1,3,0,14,15,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6216cc524c96838a4184a0a34618830c2),(1,p 0x10a0d61d6cc524b948389418420a34518828c2),(2,p 0x10a0d61b64c524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step110637 : Forces 17 181 16 [1,3,0,14,0,9,10,15,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x84e6b0cae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step110638 : Forces 17 181 16 [1,3,0,14,0,9,10,0,8,15,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(385,p 0x2141ac3662d431692a520e25062239482c518828c2),(384,p 0x2141ac3662d431692a520e25061e39482c518828c2),(385,p 0x2141ac3262d42d692a4a0e25061e314824418820c2),(769,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step139649 : Forces 17 181 17 [1,3,0,14,0,9,10,0,8,0,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139650 : Forces 17 181 17 [1,3,16,14,0,9,10,0,8,0,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step139651 : Forces 17 181 17 [1,3,0,14,16,9,10,0,8,0,15,12,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step139652 : Forces 17 181 17 [1,3,0,14,0,9,10,16,8,0,15,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step163240 : Forces 17 181 18 [1,3,0,14,0,9,10,0,8,16,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163241 : Forces 17 181 18 [1,3,17,14,0,9,10,0,8,16,15,12,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 31 ?_
  decide +kernel

theorem step163242 : Forces 17 181 18 [1,3,0,14,17,9,10,0,8,16,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 31 ?_
  decide +kernel

theorem step163243 : Forces 17 181 18 [1,3,0,14,0,9,10,17,8,16,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step163244 : Forces 17 181 18 [1,3,0,14,0,9,10,0,8,16,15,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139653 : Forces 17 181 17 [1,3,0,14,0,9,10,0,8,16,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163241⟩, True.intro⟩, step163242⟩, True.intro⟩, True.intro⟩, step163243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139654 : Forces 17 181 17 [1,3,0,14,0,9,10,0,8,0,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110639 : Forces 17 181 16 [1,3,0,14,0,9,10,0,8,0,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139650⟩, True.intro⟩, step139651⟩, True.intro⟩, True.intro⟩, step139652⟩, True.intro⟩, step139653⟩, True.intro⟩, True.intro⟩, step139654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110640 : Forces 17 181 16 [1,3,0,14,0,9,10,0,8,0,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step88972 : Forces 17 181 15 [1,3,0,14,0,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110635⟩, True.intro⟩, step110636⟩, True.intro⟩, True.intro⟩, step110637⟩, True.intro⟩, step110638⟩, step110639⟩, True.intro⟩, step110640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88973 : Forces 17 181 15 [1,3,0,0,14,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835885b31492e520e290612828f34618830c2),(1,p 0x4283587d931492e520e290612828f34518828c2),(1,p 0x6b5a5d529491084091c318818c2),(2,p 0x2e5294)] ?_
  decide +kernel

theorem step88974 : Forces 17 181 15 [1,3,0,0,0,9,10,14,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x4283587d9314916a40a51c528c4cf2c518828c2),(247,p 0x109ad61964b52452903cb24418820c2),(247,p 0xd6b4cae52923491c318818c2),(370,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step110641 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,14,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110642 : Forces 17 181 16 [1,3,15,0,0,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step139655 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,14,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139656 : Forces 17 181 17 [1,3,16,15,0,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step139657 : Forces 17 181 17 [1,3,0,15,16,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step139658 : Forces 17 181 17 [1,3,0,15,0,9,10,16,8,14,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(270,p 0x8506b109ab50c5a462d02d6726414834618830c2),(811,p 0x2141ac3262d42d691e314824418820c2),(1892,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step163245 : Forces 17 181 18 [1,3,0,15,0,9,10,0,8,14,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163246 : Forces 17 181 18 [1,3,17,15,0,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step174195 : Forces 17 181 19 [1,3,0,15,17,9,10,0,8,14,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174196 : Forces 17 181 19 [1,3,18,15,17,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 50 ?_
  decide +kernel

theorem step174197 : Forces 17 181 19 [1,3,0,15,17,9,10,18,8,14,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174198 : Forces 17 181 19 [1,3,0,15,17,9,10,0,8,14,16,12,18,6,5,2] [] Required := by
  refine collision 3 6 11 15 41 ?_
  decide +kernel

theorem step163247 : Forces 17 181 18 [1,3,0,15,17,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163248 : Forces 17 181 18 [1,3,0,15,0,9,10,17,8,14,16,12,0,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x42835839ab2239482c518828c2),(385,p 0x2139ac1e294824418820c2),(769,p 0x529418c6)] ?_
  decide +kernel

theorem step163249 : Forces 17 181 18 [1,3,0,15,0,9,10,0,8,14,16,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step139659 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163246⟩, True.intro⟩, step163247⟩, True.intro⟩, True.intro⟩, step163248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139660 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,14,0,12,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110643 : Forces 17 181 16 [1,3,0,15,0,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139656⟩, True.intro⟩, step139657⟩, True.intro⟩, True.intro⟩, step139658⟩, True.intro⟩, True.intro⟩, step139659⟩, True.intro⟩, step139660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139661 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,14,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139662 : Forces 17 181 17 [1,3,16,0,15,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step139663 : Forces 17 181 17 [1,3,0,16,15,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step139664 : Forces 17 181 17 [1,3,0,0,15,9,10,16,8,14,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step163250 : Forces 17 181 18 [1,3,0,0,15,9,10,0,8,14,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163251 : Forces 17 181 18 [1,3,17,0,15,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174199 : Forces 17 181 19 [1,3,0,17,15,9,10,0,8,14,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174200 : Forces 17 181 19 [1,3,18,17,15,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 50 ?_
  decide +kernel

theorem step174201 : Forces 17 181 19 [1,3,0,17,15,9,10,18,8,14,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174202 : Forces 17 181 19 [1,3,0,17,15,9,10,0,8,14,16,12,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step163252 : Forces 17 181 18 [1,3,0,17,15,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163253 : Forces 17 181 18 [1,3,0,0,15,9,10,17,8,14,16,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd58f2c518828c2)] ?_
  decide +kernel

theorem step163254 : Forces 17 181 18 [1,3,0,0,15,9,10,0,8,14,16,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step139665 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,14,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163251⟩, step163252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139666 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,14,0,12,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110644 : Forces 17 181 16 [1,3,0,0,15,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139662⟩, step139663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139664⟩, True.intro⟩, True.intro⟩, step139665⟩, True.intro⟩, step139666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110645 : Forces 17 181 16 [1,3,0,0,0,9,10,15,8,14,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(769,p 0x8506b0d98b50c5a45ad044d2c418820c2),(385,p 0x42835864c5a85ad244d2c418820c2),(1923,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step139667 : Forces 17 181 17 [1,3,0,0,0,9,10,0,8,14,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139668 : Forces 17 181 17 [1,3,16,0,0,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163255 : Forces 17 181 18 [1,3,0,16,0,9,10,0,8,14,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163256 : Forces 17 181 18 [1,3,17,16,0,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step174203 : Forces 17 181 19 [1,3,0,16,17,9,10,0,8,14,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174204 : Forces 17 181 19 [1,3,18,16,17,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174205 : Forces 17 181 19 [1,3,0,16,17,9,10,18,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step174206 : Forces 17 181 19 [1,3,0,16,17,9,10,0,8,14,15,12,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163257 : Forces 17 181 18 [1,3,0,16,17,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163258 : Forces 17 181 18 [1,3,0,16,0,9,10,17,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step163259 : Forces 17 181 18 [1,3,0,16,0,9,10,0,8,14,15,12,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 29 ?_
  decide +kernel

theorem step139669 : Forces 17 181 17 [1,3,0,16,0,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163256⟩, True.intro⟩, step163257⟩, True.intro⟩, True.intro⟩, step163258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163260 : Forces 17 181 18 [1,3,0,0,16,9,10,0,8,14,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163261 : Forces 17 181 18 [1,3,17,0,16,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174207 : Forces 17 181 19 [1,3,0,17,16,9,10,0,8,14,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174208 : Forces 17 181 19 [1,3,18,17,16,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174209 : Forces 17 181 19 [1,3,0,17,16,9,10,18,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step174210 : Forces 17 181 19 [1,3,0,17,16,9,10,0,8,14,15,12,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163262 : Forces 17 181 18 [1,3,0,17,16,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163263 : Forces 17 181 18 [1,3,0,0,16,9,10,17,8,14,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step163264 : Forces 17 181 18 [1,3,0,0,16,9,10,0,8,14,15,12,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 35 ?_
  decide +kernel

theorem step139670 : Forces 17 181 17 [1,3,0,0,16,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163261⟩, step163262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139671 : Forces 17 181 17 [1,3,0,0,0,9,10,16,8,14,15,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x4283583cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step139672 : Forces 17 181 17 [1,3,0,0,0,9,10,0,8,14,15,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step110646 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,14,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139668⟩, step139669⟩, step139670⟩, True.intro⟩, True.intro⟩, step139671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110647 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,14,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step88975 : Forces 17 181 15 [1,3,0,0,0,9,10,0,8,14,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110642⟩, step110643⟩, step110644⟩, True.intro⟩, True.intro⟩, step110645⟩, True.intro⟩, True.intro⟩, step110646⟩, True.intro⟩, step110647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110648 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,0,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110649 : Forces 17 181 16 [1,3,15,0,0,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step139673 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,0,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139674 : Forces 17 181 17 [1,3,16,15,0,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step139675 : Forces 17 181 17 [1,3,0,15,16,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step139676 : Forces 17 181 17 [1,3,0,15,0,9,10,16,8,0,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163265 : Forces 17 181 18 [1,3,0,15,0,9,10,0,8,16,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163266 : Forces 17 181 18 [1,3,17,15,0,9,10,0,8,16,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163267 : Forces 17 181 18 [1,3,0,15,17,9,10,0,8,16,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163268 : Forces 17 181 18 [1,3,0,15,0,9,10,17,8,16,14,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step163269 : Forces 17 181 18 [1,3,0,15,0,9,10,0,8,16,14,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step139677 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,16,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163266⟩, True.intro⟩, step163267⟩, True.intro⟩, True.intro⟩, step163268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139678 : Forces 17 181 17 [1,3,0,15,0,9,10,0,8,0,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110650 : Forces 17 181 16 [1,3,0,15,0,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139674⟩, True.intro⟩, step139675⟩, True.intro⟩, True.intro⟩, step139676⟩, True.intro⟩, step139677⟩, True.intro⟩, True.intro⟩, step139678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139679 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,0,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step139680 : Forces 17 181 17 [1,3,16,0,15,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step139681 : Forces 17 181 17 [1,3,0,16,15,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step139682 : Forces 17 181 17 [1,3,0,0,15,9,10,16,8,0,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step139683 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,16,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step139684 : Forces 17 181 17 [1,3,0,0,15,9,10,0,8,0,14,12,16,6,5,2] [] Required := by
  refine collision 4 7 11 14 34 ?_
  decide +kernel

theorem step110651 : Forces 17 181 16 [1,3,0,0,15,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139680⟩, step139681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139682⟩, True.intro⟩, step139683⟩, True.intro⟩, True.intro⟩, step139684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110652 : Forces 17 181 16 [1,3,0,0,0,9,10,15,8,0,14,12,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x2141ac20d59b314918a40b51c528c4d134618830c2),(741,p 0x42735864b52452903cd24418820c2),(370,p 0x39ad2a52923491c318818c2)] ?_
  decide +kernel

theorem step139685 : Forces 17 181 17 [1,3,0,0,0,9,10,0,8,15,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139686 : Forces 17 181 17 [1,3,16,0,0,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step163270 : Forces 17 181 18 [1,3,0,16,0,9,10,0,8,15,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163271 : Forces 17 181 18 [1,3,17,16,0,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step163272 : Forces 17 181 18 [1,3,0,16,17,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163273 : Forces 17 181 18 [1,3,0,16,0,9,10,17,8,15,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab1e314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step163274 : Forces 17 181 18 [1,3,0,16,0,9,10,0,8,15,14,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139687 : Forces 17 181 17 [1,3,0,16,0,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163271⟩, True.intro⟩, step163272⟩, True.intro⟩, True.intro⟩, step163273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163275 : Forces 17 181 18 [1,3,0,0,16,9,10,0,8,15,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163276 : Forces 17 181 18 [1,3,17,0,16,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174211 : Forces 17 181 19 [1,3,0,17,16,9,10,0,8,15,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174212 : Forces 17 181 19 [1,3,18,17,16,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 35 ?_
  decide +kernel

theorem step174213 : Forces 17 181 19 [1,3,0,17,16,9,10,18,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174214 : Forces 17 181 19 [1,3,0,17,16,9,10,0,8,15,14,12,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163277 : Forces 17 181 18 [1,3,0,17,16,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163278 : Forces 17 181 18 [1,3,0,0,16,9,10,17,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163279 : Forces 17 181 18 [1,3,0,0,16,9,10,0,8,15,14,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139688 : Forces 17 181 17 [1,3,0,0,16,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163276⟩, step163277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139689 : Forces 17 181 17 [1,3,0,0,0,9,10,16,8,15,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step139690 : Forces 17 181 17 [1,3,0,0,0,9,10,0,8,15,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step110653 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,15,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139686⟩, step139687⟩, step139688⟩, True.intro⟩, True.intro⟩, step139689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110654 : Forces 17 181 16 [1,3,0,0,0,9,10,0,8,0,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88976 : Forces 17 181 15 [1,3,0,0,0,9,10,0,8,0,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110649⟩, step110650⟩, step110651⟩, True.intro⟩, True.intro⟩, step110652⟩, True.intro⟩, step110653⟩, True.intro⟩, True.intro⟩, step110654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88977 : Forces 17 181 15 [1,3,0,0,0,9,10,0,8,0,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step71500 : Forces 17 181 14 [1,3,0,0,0,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88971⟩, step88972⟩, step88973⟩, True.intro⟩, True.intro⟩, step88974⟩, True.intro⟩, step88975⟩, step88976⟩, True.intro⟩, step88977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53025 : Forces 17 181 13 [1,3,0,0,0,9,10,0,8,0,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71500
  decide +kernel

theorem step53026 : Forces 17 181 13 [1,3,0,0,0,9,10,0,8,0,0,0,12,6,5,2] [] Required := by
  refine priced 9997 [(410,p 0x430b662925cb41c520c44f34618830c2),(205,p 0x42fb2629254941c4a0c3cd24418820c2),(103,p 0x19657294926420e34b1c318818c2),(1026,p 0x195d5294926420e34b1c318818c2),(102,p 0x195d5294922420e3491c318818c2),(51,p 0x195ca52842102c91c318818c2),(1026,p 0x195ca5282108)] ?_
  decide +kernel

theorem step11868 : Forces 17 181 11 [1,3,0,0,0,9,0,10,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(554,p 0x10c30b6629231482e51cc4cf34618830c2),(24,p 0x10c2db25a922d482a49cc44d2c518828c2),(144,p 0x10bacb25a9229482649cc3cd24418820c2),(96,p 0x10bacb25a9229482641cc34d24418820c2),(145,p 0x10bacae5a9229482641cc34d24418820c2),(24,p 0x7595d729492239cc3491c318818c2),(24,p 0x7595d529492239cc3491c318818c2),(24,p 0x1d65754a52439ce3491c318818c2),(72,p 0x1b65754a52439ce2c91c318818c2),(60,p 0x6d95ca52839ce2c91c318818c2),(72,p 0x195ca52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step53027 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,10,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53028 : Forces 17 181 13 [1,3,12,0,0,9,0,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5911ce7162108)] ?_
  decide +kernel

theorem step88978 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e626394834618830c2),(4,p 0x86184d5a862d25d728e622394834618830c2),(12,p 0x86174d5a862d25d524e622394834518828c2),(8,p 0x85b64c5a85ad255320e61e294824418820c2),(4,p 0xdb2c96b511447398314a1c318818c2),(2,p 0xdb25ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step88979 : Forces 17 181 15 [1,3,14,12,0,9,0,0,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step88980 : Forces 17 181 15 [1,3,0,12,14,9,0,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430be6ad431692ea94730839439c834618830c2),(555,p 0x21759316a16b4954c839839ca24418820c2),(556,p 0x192d6b2239ce)] ?_
  decide +kernel

theorem step88981 : Forces 17 181 15 [1,3,0,12,0,9,14,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step88982 : Forces 17 181 15 [1,3,0,12,0,9,0,14,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x21759316a16b49320e61e314824418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step110655 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step110656 : Forces 17 181 16 [1,3,15,12,0,9,0,0,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110657 : Forces 17 181 16 [1,3,0,12,15,9,0,0,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110658 : Forces 17 181 16 [1,3,0,12,0,9,15,0,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110659 : Forces 17 181 16 [1,3,0,12,0,9,0,15,8,10,14,0,0,6,5,2] [] Required := by
  refine priced 10002 [(449,p 0x2185062c6b14318918c41728e626394834618830c2),(64,p 0x10c27316318a18c49524e622394834618830c2),(320,p 0x85d318b18c51320e61e314824418820c2),(321,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step139691 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,10,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139692 : Forces 17 181 17 [1,3,16,12,0,9,0,0,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step163280 : Forces 17 181 18 [1,3,0,12,16,9,0,0,8,10,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa32b94730939439c834618830c2),(4,p 0x8506b0835635aa2eb94730839439c834618830c2),(12,p 0x8506b0735635aa2ea92730839439c834518828c2),(8,p 0x109ad6154c839839ca24418820c2),(4,p 0xd6b48a239cc1c318818c2),(2,p 0x35ad2239ce1c318818c2)] ?_
  decide +kernel

theorem step163281 : Forces 17 181 18 [1,3,17,12,16,9,0,0,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 29 ?_
  decide +kernel

theorem step177212 : Forces 17 181 20 [1,3,0,12,16,9,17,0,8,10,14,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177213 : Forces 17 181 20 [1,3,19,12,16,9,17,0,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 47 ?_
  decide +kernel

theorem step177214 : Forces 17 181 20 [1,3,0,12,16,9,17,19,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 37 ?_
  decide +kernel

theorem step177215 : Forces 17 181 20 [1,3,0,12,16,9,17,0,8,10,14,15,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174215 : Forces 17 181 19 [1,3,0,12,16,9,17,0,8,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163282 : Forces 17 181 18 [1,3,0,12,16,9,17,0,8,10,14,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174215
  decide +kernel

theorem step163283 : Forces 17 181 18 [1,3,0,12,16,9,0,17,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163284 : Forces 17 181 18 [1,3,0,12,16,9,0,0,8,10,14,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step139693 : Forces 17 181 17 [1,3,0,12,16,9,0,0,8,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163282⟩, step163283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139694 : Forces 17 181 17 [1,3,0,12,0,9,16,0,8,10,14,15,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step139695 : Forces 17 181 17 [1,3,0,12,0,9,0,16,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139696 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,10,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110660 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139692⟩, True.intro⟩, step139693⟩, True.intro⟩, step139694⟩, step139695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110661 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,14,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c59062873126572ce626414834618830c2),(1000,p 0x3663165511ce61a314824418820c2),(667,p 0x631844739c294a)] ?_
  decide +kernel

theorem step88983 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110656⟩, True.intro⟩, step110657⟩, True.intro⟩, step110658⟩, step110659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110660⟩, step110661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110662 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step110663 : Forces 17 181 16 [1,3,15,12,0,9,0,0,8,10,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110664 : Forces 17 181 16 [1,3,0,12,15,9,0,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692ea92730739439c82c518828c2)] ?_
  decide +kernel

theorem step110665 : Forces 17 181 16 [1,3,0,12,0,9,15,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d42d692a4a0e21061e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step110666 : Forces 17 181 16 [1,3,0,12,0,9,0,15,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd619316a16b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step139697 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,10,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139698 : Forces 17 181 17 [1,3,16,12,0,9,0,0,8,10,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a44739c294a)] ?_
  decide +kernel

theorem step139699 : Forces 17 181 17 [1,3,0,12,16,9,0,0,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139700 : Forces 17 181 17 [1,3,0,12,0,9,16,0,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step139701 : Forces 17 181 17 [1,3,0,12,0,9,0,16,8,10,15,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd61320e61e314824418820c2)] ?_
  decide +kernel

theorem step139702 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,10,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110667 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139698⟩, True.intro⟩, step139699⟩, True.intro⟩, step139700⟩, step139701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110668 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,10,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step88984 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110663⟩, True.intro⟩, step110664⟩, True.intro⟩, step110665⟩, step110666⟩, True.intro⟩, True.intro⟩, step110667⟩, True.intro⟩, step110668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88985 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,10,0,0,14,6,5,2] [] Required := by
  refine priced 10001 [(333,p 0x2184d5a862d25d528e62239482c518828c2),(334,p 0x216cc5a862d25d524e61e314824418820c2),(1666,p 0xcae5ad44cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71501 : Forces 17 181 14 [1,3,0,12,0,9,0,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88979⟩, True.intro⟩, step88980⟩, True.intro⟩, step88981⟩, step88982⟩, True.intro⟩, True.intro⟩, step88983⟩, step88984⟩, step88985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53029 : Forces 17 181 13 [1,3,0,12,0,9,0,0,8,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71501
  decide +kernel

end Pure17L181
