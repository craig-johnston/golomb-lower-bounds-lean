import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6234 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6235 : Forces 15 137 11 [1,3,10,0,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d74e5a872d25d528e62278c41862083102),(666,p 0x3ab96b5154473986922106)] ?_
  decide +kernel

theorem step14481 : Forces 15 137 12 [1,3,0,10,0,8,0,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step14482 : Forces 15 137 12 [1,3,11,10,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step14483 : Forces 15 137 12 [1,3,0,10,11,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step25752 : Forces 15 137 13 [1,3,0,10,0,8,11,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25753 : Forces 15 137 13 [1,3,12,10,0,8,11,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25754 : Forces 15 137 13 [1,3,0,10,12,8,11,0,9,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25755 : Forces 15 137 13 [1,3,0,10,0,8,11,12,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25756 : Forces 15 137 13 [1,3,0,10,0,8,11,0,9,6,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25757 : Forces 15 137 13 [1,3,0,10,0,8,11,0,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step14484 : Forces 15 137 12 [1,3,0,10,0,8,11,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25753⟩, True.intro⟩, step25754⟩, True.intro⟩, True.intro⟩, step25755⟩, True.intro⟩, True.intro⟩, step25756⟩, step25757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25758 : Forces 15 137 13 [1,3,0,10,0,8,0,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25759 : Forces 15 137 13 [1,3,12,10,0,8,0,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25760 : Forces 15 137 13 [1,3,0,10,12,8,0,11,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step25761 : Forces 15 137 13 [1,3,0,10,0,8,12,11,9,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step25762 : Forces 15 137 13 [1,3,0,10,0,8,0,11,9,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25763 : Forces 15 137 13 [1,3,0,10,0,8,0,11,9,6,0,12,5,2] [] Required := by
  refine priced 42 [(3,p 0x3a72d4396916b41528e622394834618830c2),(1,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step14485 : Forces 15 137 12 [1,3,0,10,0,8,0,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25759⟩, True.intro⟩, step25760⟩, True.intro⟩, step25761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25762⟩, step25763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14486 : Forces 15 137 12 [1,3,0,10,0,8,0,0,9,6,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step14487 : Forces 15 137 12 [1,3,0,10,0,8,0,0,9,6,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e622394834618830c2),(370,p 0x16b5933c7398294a1c318818c2),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step6236 : Forces 15 137 11 [1,3,0,10,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14482⟩, True.intro⟩, step14483⟩, True.intro⟩, step14484⟩, step14485⟩, True.intro⟩, True.intro⟩, step14486⟩, step14487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6237 : Forces 15 137 11 [1,3,0,0,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step14488 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step14489 : Forces 15 137 12 [1,3,11,0,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step25764 : Forces 15 137 13 [1,3,0,11,0,8,10,0,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25765 : Forces 15 137 13 [1,3,12,11,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25766 : Forces 15 137 13 [1,3,0,11,12,8,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step25767 : Forces 15 137 13 [1,3,0,11,0,8,10,12,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25768 : Forces 15 137 13 [1,3,0,11,0,8,10,0,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step33422 : Forces 15 137 14 [1,3,0,11,0,8,10,0,9,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33423 : Forces 15 137 14 [1,3,13,11,0,8,10,0,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33424 : Forces 15 137 14 [1,3,0,11,13,8,10,0,9,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step37630 : Forces 15 137 15 [1,3,0,11,0,8,10,13,9,6,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37631 : Forces 15 137 15 [1,3,14,11,0,8,10,13,9,6,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step37632 : Forces 15 137 15 [1,3,0,11,14,8,10,13,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step37633 : Forces 15 137 15 [1,3,0,11,0,8,10,13,9,6,14,12,5,2] [] Required := by
  refine collision 5 8 10 13 31 ?_
  decide +kernel

theorem step33425 : Forces 15 137 14 [1,3,0,11,0,8,10,13,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step37630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37631⟩, True.intro⟩, step37632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33426 : Forces 15 137 14 [1,3,0,11,0,8,10,0,9,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25769 : Forces 15 137 13 [1,3,0,11,0,8,10,0,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33423⟩, True.intro⟩, step33424⟩, True.intro⟩, True.intro⟩, step33425⟩, True.intro⟩, True.intro⟩, step33426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14490 : Forces 15 137 12 [1,3,0,11,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25765⟩, True.intro⟩, step25766⟩, True.intro⟩, True.intro⟩, step25767⟩, True.intro⟩, True.intro⟩, step25768⟩, step25769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14491 : Forces 15 137 12 [1,3,0,0,11,8,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14492 : Forces 15 137 12 [1,3,0,0,0,8,10,11,9,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step14493 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,6,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step14494 : Forces 15 137 12 [1,3,0,0,0,8,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6238 : Forces 15 137 11 [1,3,0,0,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14489⟩, step14490⟩, step14491⟩, True.intro⟩, True.intro⟩, step14492⟩, True.intro⟩, True.intro⟩, step14493⟩, step14494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14495 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step14496 : Forces 15 137 12 [1,3,11,0,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step25770 : Forces 15 137 13 [1,3,0,11,0,8,0,10,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step25771 : Forces 15 137 13 [1,3,12,11,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step25772 : Forces 15 137 13 [1,3,0,11,12,8,0,10,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step25773 : Forces 15 137 13 [1,3,0,11,0,8,12,10,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step25774 : Forces 15 137 13 [1,3,0,11,0,8,0,10,9,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step25775 : Forces 15 137 13 [1,3,0,11,0,8,0,10,9,6,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step14497 : Forces 15 137 12 [1,3,0,11,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25771⟩, True.intro⟩, step25772⟩, True.intro⟩, step25773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25774⟩, step25775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14498 : Forces 15 137 12 [1,3,0,0,11,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step14499 : Forces 15 137 12 [1,3,0,0,0,8,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step14500 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine priced 14 [(1,p 0xe9cc58e628731231882e59cc4cf34618830c2)] ?_
  decide +kernel

theorem step14501 : Forces 15 137 12 [1,3,0,0,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine priced 10003 [(135,p 0x74e5a872d231682a51cc4cf34618830c2),(270,p 0x74e5a872d231682a51cc44f34618830c2),(271,p 0x74e5a872d22d682a51cc44f34518828c2),(810,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step6239 : Forces 15 137 11 [1,3,0,0,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14496⟩, step14497⟩, step14498⟩, True.intro⟩, step14499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14500⟩, step14501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6240 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x1d398b1cc50e624cae59cc44f34618830c2),(3,p 0x1d398b1cc50c624baa49cc44f34518828c2),(1,p 0x74c62c89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6241 : Forces 15 137 11 [1,3,0,0,0,8,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2595 : Forces 15 137 10 [1,3,0,0,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6235⟩, step6236⟩, step6237⟩, True.intro⟩, step6238⟩, step6239⟩, True.intro⟩, True.intro⟩, step6240⟩, step6241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2596 : Forces 15 137 10 [1,3,0,0,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10002 [(67,p 0x3a7316398a3abae59cc44f34618830c2),(100,p 0x3a7316398a32bae51cc44f34618830c2),(566,p 0x3a7316398a32baa49cc44f34518828c2),(134,p 0x3a7316398a2ebaa49cc44d2c418820c2),(133,p 0x3a7316398a2eaa641cc3cb24418820c2),(133,p 0x63184d13c7398294a1c318818c2)] ?_
  decide +kernel

end Pure15L137
