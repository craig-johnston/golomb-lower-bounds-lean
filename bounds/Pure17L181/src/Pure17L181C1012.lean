import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89042 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,0,10,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89043 : Forces 17 181 15 [1,3,14,0,0,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5111ce7162108)] ?_
  decide +kernel

theorem step110788 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,0,10,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step110789 : Forces 17 181 16 [1,3,15,14,0,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step110790 : Forces 17 181 16 [1,3,0,14,15,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x2141ac20d59b314932b94730939439c834618830c2),(263,p 0x2141ac20d59931492ea92730839439c834618830c2),(527,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step139883 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,0,10,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139884 : Forces 17 181 17 [1,3,16,14,0,9,15,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step139885 : Forces 17 181 17 [1,3,0,14,16,9,15,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a34518828c2),(1667,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step139886 : Forces 17 181 17 [1,3,0,14,0,9,15,16,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step139887 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step139888 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,0,10,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step110791 : Forces 17 181 16 [1,3,0,14,0,9,15,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139884⟩, True.intro⟩, step139885⟩, True.intro⟩, True.intro⟩, step139886⟩, True.intro⟩, step139887⟩, True.intro⟩, True.intro⟩, step139888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110792 : Forces 17 181 16 [1,3,0,14,0,9,0,15,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9999 [(455,p 0x2141ac20d59b314918a41728e626394834618830c2),(227,p 0x2141ac20d59b314918a41524e622394834618830c2),(113,p 0x2141ac1cd599314916a41324e61e31482c418820c2),(682,p 0x14a50739c18c6),(341,p 0x739c18c6)] ?_
  decide +kernel

theorem step110793 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,15,10,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735465728e622394834618830c2),(666,p 0x1ad6933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step110794 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,0,10,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89044 : Forces 17 181 15 [1,3,0,14,0,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110789⟩, True.intro⟩, step110790⟩, True.intro⟩, step110791⟩, step110792⟩, True.intro⟩, step110793⟩, True.intro⟩, True.intro⟩, step110794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89045 : Forces 17 181 15 [1,3,0,0,14,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab36629265728e612728f34618830c2),(185,p 0x42835841ab3662925d524e610728f34618830c2),(278,p 0x1ad69729492278e73091c318818c2),(92,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step110795 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,0,10,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110796 : Forces 17 181 16 [1,3,15,0,0,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step139889 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,0,10,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139890 : Forces 17 181 17 [1,3,16,15,0,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step139891 : Forces 17 181 17 [1,3,0,15,16,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9998 [(577,p 0x8506b083566cc524c96838a4184a0a34618830c2),(192,p 0x8506b083566cc524b948389418420a34618830c2),(577,p 0xa52818c6)] ?_
  decide +kernel

theorem step163425 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,0,10,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174253 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,0,10,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174254 : Forces 17 181 19 [1,3,17,15,18,9,14,16,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c)] ?_
  decide +kernel

theorem step174255 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,18,10,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step174256 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,0,10,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step163426 : Forces 17 181 18 [1,3,17,15,0,9,14,16,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174255⟩, True.intro⟩, True.intro⟩, step174256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163427 : Forces 17 181 18 [1,3,0,15,17,9,14,16,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step163428 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,17,10,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step163429 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,0,10,12,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step139892 : Forces 17 181 17 [1,3,0,15,0,9,14,16,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163426⟩, True.intro⟩, step163427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163428⟩, True.intro⟩, True.intro⟩, step163429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163430 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,16,10,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step174257 : Forces 17 181 19 [1,3,17,15,0,9,14,0,8,16,10,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step174258 : Forces 17 181 19 [1,3,17,15,18,9,14,0,8,16,10,12,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58d6a8b948389418420a),(3,p 0xd6b44a10)] ?_
  decide +kernel

theorem step174259 : Forces 17 181 19 [1,3,17,15,0,9,14,18,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174260 : Forces 17 181 19 [1,3,17,15,0,9,14,0,8,16,10,12,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step163431 : Forces 17 181 18 [1,3,17,15,0,9,14,0,8,16,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174258⟩, True.intro⟩, True.intro⟩, step174259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163432 : Forces 17 181 18 [1,3,0,15,17,9,14,0,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step174261 : Forces 17 181 19 [1,3,0,15,0,9,14,17,8,16,10,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174262 : Forces 17 181 19 [1,3,18,15,0,9,14,17,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step174263 : Forces 17 181 19 [1,3,0,15,18,9,14,17,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 41 ?_
  decide +kernel

theorem step174264 : Forces 17 181 19 [1,3,0,15,0,9,14,17,8,16,10,12,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step163433 : Forces 17 181 18 [1,3,0,15,0,9,14,17,8,16,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174262⟩, True.intro⟩, step174263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163434 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,16,10,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139893 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,16,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163431⟩, True.intro⟩, step163432⟩, True.intro⟩, True.intro⟩, step163433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139894 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,0,10,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step110797 : Forces 17 181 16 [1,3,0,15,0,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139890⟩, True.intro⟩, step139891⟩, True.intro⟩, True.intro⟩, step139892⟩, True.intro⟩, step139893⟩, True.intro⟩, True.intro⟩, step139894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110798 : Forces 17 181 16 [1,3,0,0,15,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(185,p 0x2141ac20d59b31492e520e250610828f34618830c2),(278,p 0x1ad69729491084091c318818c2),(92,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step110799 : Forces 17 181 16 [1,3,0,0,0,9,14,15,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110800 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step110801 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,0,10,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step89046 : Forces 17 181 15 [1,3,0,0,0,9,14,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110796⟩, step110797⟩, step110798⟩, True.intro⟩, True.intro⟩, step110799⟩, True.intro⟩, step110800⟩, True.intro⟩, True.intro⟩, step110801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89047 : Forces 17 181 15 [1,3,0,0,0,9,0,14,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step89048 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,14,10,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step89049 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,0,10,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71509 : Forces 17 181 14 [1,3,0,0,0,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89043⟩, step89044⟩, step89045⟩, True.intro⟩, step89046⟩, step89047⟩, True.intro⟩, step89048⟩, True.intro⟩, True.intro⟩, step89049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53043 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,10,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71509
  decide +kernel

theorem step53044 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,10,0,12,6,5,2] [] Required := by
  refine priced 9999 [(167,p 0x4283166cc524baa51cc4cf34618830c2),(166,p 0x4283166cc524baa49cc44f2c518828c2),(500,p 0x42731664b524aa649cc3cd24418820c2),(1167,p 0x63185ca52499e39cc34b1c318818c2),(500,p 0x44739c2108)] ?_
  decide +kernel

theorem step53045 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,0,10,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53046 : Forces 17 181 13 [1,3,12,0,0,9,0,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step53047 : Forces 17 181 13 [1,3,0,12,0,9,0,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0eb262925d524e61e39482c518828c2),(1,p 0x5ca52888e738529418c6)] ?_
  decide +kernel

theorem step53048 : Forces 17 181 13 [1,3,0,0,12,9,0,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(324,p 0x8506b10b6629265728e612728f34618830c2),(417,p 0x8506b10b662925d528e612728f34618830c2),(92,p 0x735a65529492678e73091c318818c2),(93,p 0x735a5d529492278e73091c318818c2),(185,p 0x5d529492278e73091c318818c2),(46,p 0xa52839ce)] ?_
  decide +kernel

theorem step89050 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step89051 : Forces 17 181 15 [1,3,14,0,0,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2e52942108162108)] ?_
  decide +kernel

theorem step110802 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110803 : Forces 17 181 16 [1,3,15,14,0,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a508420294a)] ?_
  decide +kernel

theorem step110804 : Forces 17 181 16 [1,3,0,14,15,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x10a0d6216cc524c96838a4184a0a34618830c2),(1,p 0x10a0d61d6cc524b948389418420a34518828c2),(2,p 0x10a0d61b64c524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step110805 : Forces 17 181 16 [1,3,0,14,0,9,12,15,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c5245a9029472239482c518828c2),(477,p 0x1ad69754a524294a1c318818c2)] ?_
  decide +kernel

theorem step139895 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139896 : Forces 17 181 17 [1,3,16,14,0,9,12,0,8,15,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(870,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(434,p 0x2135ac3262d42d692a4a0e21061e2948),(435,p 0x16b588420294a)] ?_
  decide +kernel

theorem step139897 : Forces 17 181 17 [1,3,0,14,16,9,12,0,8,15,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0x8506b109ab50c5a4b94838a4184a0a34618830c2),(454,p 0x8506b0d98b50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step139898 : Forces 17 181 17 [1,3,0,14,0,9,12,16,8,15,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(270,p 0x8506b109ab50c5a462d02d6726414834618830c2),(811,p 0x2141ac3262d42d691e314824418820c2),(1892,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step163435 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,15,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163436 : Forces 17 181 18 [1,3,17,14,0,9,12,0,8,15,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 31 ?_
  decide +kernel

theorem step163437 : Forces 17 181 18 [1,3,0,14,17,9,12,0,8,15,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163438 : Forces 17 181 18 [1,3,0,14,0,9,12,17,8,15,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835839ab2239482c518828c2),(588,p 0x213dac1e314824418820c2),(1177,p 0x529418c6)] ?_
  decide +kernel

theorem step163439 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,15,16,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139899 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163436⟩, True.intro⟩, step163437⟩, True.intro⟩, True.intro⟩, step163438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139900 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step110806 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,15,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139896⟩, True.intro⟩, step139897⟩, True.intro⟩, True.intro⟩, step139898⟩, True.intro⟩, True.intro⟩, step139899⟩, True.intro⟩, step139900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139901 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,0,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139902 : Forces 17 181 17 [1,3,16,14,0,9,12,0,8,0,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step139903 : Forces 17 181 17 [1,3,0,14,16,9,12,0,8,0,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139904 : Forces 17 181 17 [1,3,0,14,0,9,12,16,8,0,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0735664c5245a90294722394834518828c2),(588,p 0x213dac325a9229481e314824418820c2),(589,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step163440 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,16,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163441 : Forces 17 181 18 [1,3,17,14,0,9,12,0,8,16,15,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 31 ?_
  decide +kernel

theorem step163442 : Forces 17 181 18 [1,3,0,14,17,9,12,0,8,16,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 31 ?_
  decide +kernel

theorem step163443 : Forces 17 181 18 [1,3,0,14,0,9,12,17,8,16,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163444 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,16,15,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139905 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,16,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163441⟩, True.intro⟩, step163442⟩, True.intro⟩, True.intro⟩, step163443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139906 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,0,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110807 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139902⟩, True.intro⟩, step139903⟩, True.intro⟩, True.intro⟩, step139904⟩, True.intro⟩, step139905⟩, True.intro⟩, True.intro⟩, step139906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110808 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89052 : Forces 17 181 15 [1,3,0,14,0,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110803⟩, True.intro⟩, step110804⟩, True.intro⟩, True.intro⟩, step110805⟩, True.intro⟩, step110806⟩, step110807⟩, True.intro⟩, step110808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89053 : Forces 17 181 15 [1,3,0,0,14,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835885b3149325a0e290612828f34618830c2),(371,p 0x42835885b31492e520e290612828f34618830c2),(370,p 0x6b5a5d529491084091c318818c2)] ?_
  decide +kernel

theorem step89054 : Forces 17 181 15 [1,3,0,0,0,9,12,14,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835885b314918a40b51c528c4cf34618830c2),(513,p 0x109cd61964b52452903cd24418820c2),(256,p 0x35ad2e52942c91c318818c2)] ?_
  decide +kernel

theorem step110809 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110810 : Forces 17 181 16 [1,3,15,0,0,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step139907 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139908 : Forces 17 181 17 [1,3,16,15,0,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step139909 : Forces 17 181 17 [1,3,0,15,16,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step139910 : Forces 17 181 17 [1,3,0,15,0,9,12,16,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(270,p 0x8506b109ab50c5a462d02d6726414834618830c2),(811,p 0x2141ac3262d42d691e314824418820c2),(1892,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step163445 : Forces 17 181 18 [1,3,0,15,0,9,12,0,8,14,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163446 : Forces 17 181 18 [1,3,17,15,0,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163447 : Forces 17 181 18 [1,3,0,15,17,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163448 : Forces 17 181 18 [1,3,0,15,0,9,12,17,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step163449 : Forces 17 181 18 [1,3,0,15,0,9,12,0,8,14,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step139911 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163446⟩, True.intro⟩, step163447⟩, True.intro⟩, True.intro⟩, step163448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139912 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110811 : Forces 17 181 16 [1,3,0,15,0,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139908⟩, True.intro⟩, step139909⟩, True.intro⟩, True.intro⟩, step139910⟩, True.intro⟩, True.intro⟩, step139911⟩, True.intro⟩, step139912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139913 : Forces 17 181 17 [1,3,0,0,15,9,12,0,8,14,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139914 : Forces 17 181 17 [1,3,16,0,15,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step139915 : Forces 17 181 17 [1,3,0,16,15,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step139916 : Forces 17 181 17 [1,3,0,0,15,9,12,16,8,14,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step163450 : Forces 17 181 18 [1,3,0,0,15,9,12,0,8,14,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163451 : Forces 17 181 18 [1,3,17,0,15,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174265 : Forces 17 181 19 [1,3,0,17,15,9,12,0,8,14,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174266 : Forces 17 181 19 [1,3,18,17,15,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 38 ?_
  decide +kernel

theorem step174267 : Forces 17 181 19 [1,3,0,17,15,9,12,18,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174268 : Forces 17 181 19 [1,3,0,17,15,9,12,0,8,14,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step163452 : Forces 17 181 18 [1,3,0,17,15,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163453 : Forces 17 181 18 [1,3,0,0,15,9,12,17,8,14,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step163454 : Forces 17 181 18 [1,3,0,0,15,9,12,0,8,14,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step139917 : Forces 17 181 17 [1,3,0,0,15,9,12,0,8,14,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163451⟩, step163452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139918 : Forces 17 181 17 [1,3,0,0,15,9,12,0,8,14,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110812 : Forces 17 181 16 [1,3,0,0,15,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139914⟩, step139915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139916⟩, True.intro⟩, True.intro⟩, step139917⟩, True.intro⟩, step139918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110813 : Forces 17 181 16 [1,3,0,0,0,9,12,15,8,14,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step139919 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,14,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139920 : Forces 17 181 17 [1,3,16,0,0,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163455 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,14,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163456 : Forces 17 181 18 [1,3,17,16,0,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step174269 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,14,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174270 : Forces 17 181 19 [1,3,18,16,17,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174271 : Forces 17 181 19 [1,3,0,16,17,9,12,18,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step174272 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,14,15,10,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163457 : Forces 17 181 18 [1,3,0,16,17,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163458 : Forces 17 181 18 [1,3,0,16,0,9,12,17,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163459 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,14,15,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139921 : Forces 17 181 17 [1,3,0,16,0,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163456⟩, True.intro⟩, step163457⟩, True.intro⟩, True.intro⟩, step163458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139922 : Forces 17 181 17 [1,3,0,0,16,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139923 : Forces 17 181 17 [1,3,0,0,0,9,12,16,8,14,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step139924 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,14,15,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step110814 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139920⟩, step139921⟩, step139922⟩, True.intro⟩, True.intro⟩, step139923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110815 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89055 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,14,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110810⟩, step110811⟩, step110812⟩, True.intro⟩, True.intro⟩, step110813⟩, True.intro⟩, True.intro⟩, step110814⟩, True.intro⟩, step110815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110816 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,0,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110817 : Forces 17 181 16 [1,3,15,0,0,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step139925 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,0,14,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139926 : Forces 17 181 17 [1,3,16,15,0,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step139927 : Forces 17 181 17 [1,3,0,15,16,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step139928 : Forces 17 181 17 [1,3,0,15,0,9,12,16,8,0,14,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139929 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,16,14,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step139930 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,0,14,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110818 : Forces 17 181 16 [1,3,0,15,0,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139926⟩, True.intro⟩, step139927⟩, True.intro⟩, True.intro⟩, step139928⟩, True.intro⟩, step139929⟩, True.intro⟩, True.intro⟩, step139930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110819 : Forces 17 181 16 [1,3,0,0,15,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step110820 : Forces 17 181 16 [1,3,0,0,0,9,12,15,8,0,14,10,0,6,5,2] [] Required := by
  refine priced 9999 [(620,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(155,p 0x8506b06b5664c52452903cd24418820c2),(310,p 0x35ad2a52922c91c318818c2),(233,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step139931 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,15,14,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139932 : Forces 17 181 17 [1,3,16,0,0,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163460 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,15,14,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163461 : Forces 17 181 18 [1,3,17,16,0,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step174273 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,15,14,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174274 : Forces 17 181 19 [1,3,18,16,17,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174275 : Forces 17 181 19 [1,3,0,16,17,9,12,18,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step174276 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,15,14,10,18,6,5,2] [] Required := by
  refine collision 9 11 12 15 29 ?_
  decide +kernel

theorem step163462 : Forces 17 181 18 [1,3,0,16,17,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163463 : Forces 17 181 18 [1,3,0,16,0,9,12,17,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 29 ?_
  decide +kernel

theorem step163464 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,15,14,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139933 : Forces 17 181 17 [1,3,0,16,0,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163461⟩, True.intro⟩, step163462⟩, True.intro⟩, True.intro⟩, step163463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139934 : Forces 17 181 17 [1,3,0,0,16,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step139935 : Forces 17 181 17 [1,3,0,0,0,9,12,16,8,15,14,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139936 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,15,14,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 16 29 ?_
  decide +kernel

theorem step110821 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,15,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139932⟩, step139933⟩, step139934⟩, True.intro⟩, True.intro⟩, step139935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110822 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,0,14,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89056 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110817⟩, step110818⟩, step110819⟩, True.intro⟩, True.intro⟩, step110820⟩, True.intro⟩, step110821⟩, True.intro⟩, True.intro⟩, step110822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89057 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step71510 : Forces 17 181 14 [1,3,0,0,0,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89051⟩, step89052⟩, step89053⟩, True.intro⟩, True.intro⟩, step89054⟩, True.intro⟩, step89055⟩, step89056⟩, True.intro⟩, step89057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53049 : Forces 17 181 13 [1,3,0,0,0,9,12,0,8,0,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71510
  decide +kernel

theorem step53050 : Forces 17 181 13 [1,3,0,0,0,9,0,12,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(510,p 0x8506b10b6629231482e51cc4cf34618830c2),(63,p 0x8506b10b6629231482a51cc4cf34618830c2),(319,p 0x8506b0cb25a9229482649cc3cd24418820c2),(382,p 0x5ca52839ce2c91c318818c2),(64,p 0x17294a1218c6),(191,p 0xa5282108),(63,p 0x5294)] ?_
  decide +kernel

end Pure17L181
