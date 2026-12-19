import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90346 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step90347 : Forces 17 181 15 [1,3,14,12,0,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step90348 : Forces 17 181 15 [1,3,0,12,14,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x430a0c59931492ea92730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step113560 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113561 : Forces 17 181 16 [1,3,15,12,0,9,14,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step113562 : Forces 17 181 16 [1,3,0,12,15,9,14,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10c2831664c524b948389418420a34618830c2),(1667,p 0xa5284210)] ?_
  decide +kernel

theorem step143903 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143904 : Forces 17 181 17 [1,3,16,12,0,9,14,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step143905 : Forces 17 181 17 [1,3,0,12,16,9,14,15,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step166654 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166655 : Forces 17 181 18 [1,3,17,12,0,9,14,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step166656 : Forces 17 181 18 [1,3,0,12,17,9,14,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step166657 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,16,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step166658 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,16,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step143906 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166655⟩, True.intro⟩, step166656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166657⟩, step166658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166659 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166660 : Forces 17 181 18 [1,3,17,12,0,9,14,15,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step166661 : Forces 17 181 18 [1,3,0,12,17,9,14,15,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step166662 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step166663 : Forces 17 181 18 [1,3,0,12,0,9,14,15,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step143907 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166660⟩, True.intro⟩, step166661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166662⟩, True.intro⟩, True.intro⟩, step166663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143908 : Forces 17 181 17 [1,3,0,12,0,9,14,15,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step113563 : Forces 17 181 16 [1,3,0,12,0,9,14,15,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143904⟩, True.intro⟩, step143905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143906⟩, True.intro⟩, step143907⟩, step143908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113564 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113565 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113566 : Forces 17 181 16 [1,3,0,12,0,9,14,0,10,0,8,0,15,6,5,2] [] Required := by
  refine priced 9996 [(72,p 0x10a0c5a13549325a0e2d0626414834618830c2),(435,p 0x10a0c59b31492e5a0e290622394834618830c2),(181,p 0x109cc5992d492a4a0e25061e314824418820c2),(471,p 0xd98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90349 : Forces 17 181 15 [1,3,0,12,0,9,14,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113561⟩, True.intro⟩, step113562⟩, True.intro⟩, True.intro⟩, step113563⟩, True.intro⟩, step113564⟩, True.intro⟩, step113565⟩, step113566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113567 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113568 : Forces 17 181 16 [1,3,15,12,0,9,0,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step113569 : Forces 17 181 16 [1,3,0,12,15,9,0,14,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step113570 : Forces 17 181 16 [1,3,0,12,0,9,15,14,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step143909 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c41728e626394834618830c2),(4,p 0x10c28316358a18c49728e622394834618830c2),(12,p 0x10c27316358a18c49524e622394834518828c2),(8,p 0x85b318b18c51320e61e294824418820c2),(4,p 0xdb26316447398314a1c318818c2),(2,p 0xd98c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step143910 : Forces 17 181 17 [1,3,16,12,0,9,0,14,10,15,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5911ce61a3148)] ?_
  decide +kernel

theorem step143911 : Forces 17 181 17 [1,3,0,12,16,9,0,14,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step143912 : Forces 17 181 17 [1,3,0,12,0,9,16,14,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step143913 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step143914 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x85062c8314358918c4172ce626414834618830c2),(1250,p 0xc98c5911ce61a294824318818c2)] ?_
  decide +kernel

theorem step113571 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143910⟩, True.intro⟩, step143911⟩, True.intro⟩, step143912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143913⟩, step143914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143915 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step143916 : Forces 17 181 17 [1,3,16,12,0,9,0,14,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106acd98a48c520a9273111ca40c51862883142),(1539,p 0xa52839ce)] ?_
  decide +kernel

theorem step143917 : Forces 17 181 17 [1,3,0,12,16,9,0,14,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step166664 : Forces 17 181 18 [1,3,0,12,0,9,16,14,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175583 : Forces 17 181 19 [1,3,17,12,0,9,16,14,10,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175584 : Forces 17 181 19 [1,3,17,12,18,9,16,14,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step177496 : Forces 17 181 20 [1,3,17,12,0,9,16,14,10,18,8,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177497 : Forces 17 181 20 [1,3,17,12,19,9,16,14,10,18,8,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 51 ?_
  decide +kernel

theorem step177498 : Forces 17 181 20 [1,3,17,12,0,9,16,14,10,18,8,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step175585 : Forces 17 181 19 [1,3,17,12,0,9,16,14,10,18,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175586 : Forces 17 181 19 [1,3,17,12,0,9,16,14,10,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step166665 : Forces 17 181 18 [1,3,17,12,0,9,16,14,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175585⟩, True.intro⟩, True.intro⟩, step175586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166666 : Forces 17 181 18 [1,3,0,12,17,9,16,14,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166667 : Forces 17 181 18 [1,3,0,12,0,9,16,14,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 40 ?_
  decide +kernel

theorem step166668 : Forces 17 181 18 [1,3,0,12,0,9,16,14,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step143918 : Forces 17 181 17 [1,3,0,12,0,9,16,14,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166665⟩, True.intro⟩, step166666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166667⟩, True.intro⟩, True.intro⟩, step166668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143919 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step143920 : Forces 17 181 17 [1,3,0,12,0,9,0,14,10,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113572 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143916⟩, True.intro⟩, step143917⟩, True.intro⟩, step143918⟩, True.intro⟩, True.intro⟩, step143919⟩, True.intro⟩, True.intro⟩, step143920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113573 : Forces 17 181 16 [1,3,0,12,0,9,0,14,10,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(657,p 0x10a0c59b314916a41728e622394834618830c2),(50,p 0x10a0c5992d4916a41324e61e314824418820c2),(303,p 0xd98c5972d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step90350 : Forces 17 181 15 [1,3,0,12,0,9,0,14,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113568⟩, True.intro⟩, step113569⟩, True.intro⟩, step113570⟩, True.intro⟩, True.intro⟩, step113571⟩, True.intro⟩, step113572⟩, step113573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113574 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step113575 : Forces 17 181 16 [1,3,15,12,0,9,0,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step113576 : Forces 17 181 16 [1,3,0,12,15,9,0,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step113577 : Forces 17 181 16 [1,3,0,12,0,9,15,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143921 : Forces 17 181 17 [1,3,0,12,0,9,0,15,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c41728e626394834618830c2),(4,p 0x10c28316358a18c49728e622394834618830c2),(12,p 0x10c27316358a18c49524e622394834518828c2),(8,p 0x85b318b18c51320e61e294824418820c2),(4,p 0xdb26316447398314a1c318818c2),(2,p 0xd98c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step143922 : Forces 17 181 17 [1,3,16,12,0,9,0,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step143923 : Forces 17 181 17 [1,3,0,12,16,9,0,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step143924 : Forces 17 181 17 [1,3,0,12,0,9,16,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step143925 : Forces 17 181 17 [1,3,0,12,0,9,0,15,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143926 : Forces 17 181 17 [1,3,0,12,0,9,0,15,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113578 : Forces 17 181 16 [1,3,0,12,0,9,0,15,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143922⟩, True.intro⟩, step143923⟩, True.intro⟩, step143924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143925⟩, step143926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143927 : Forces 17 181 17 [1,3,0,12,0,9,0,0,10,14,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step143928 : Forces 17 181 17 [1,3,16,12,0,9,0,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step143929 : Forces 17 181 17 [1,3,0,12,16,9,0,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 37 ?_
  decide +kernel

theorem step166669 : Forces 17 181 18 [1,3,0,12,0,9,16,0,10,14,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166670 : Forces 17 181 18 [1,3,17,12,0,9,16,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step166671 : Forces 17 181 18 [1,3,0,12,17,9,16,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(513,p 0x2141ac20d58d6a8c96838a418420a34618830c2),(256,p 0x2141ac20d58d6a8b948389418420a34618830c2),(769,p 0x842018c6)] ?_
  decide +kernel

theorem step175587 : Forces 17 181 19 [1,3,0,12,0,9,16,17,10,14,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175588 : Forces 17 181 19 [1,3,18,12,0,9,16,17,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175589 : Forces 17 181 19 [1,3,0,12,18,9,16,17,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175590 : Forces 17 181 19 [1,3,0,12,0,9,16,17,10,14,8,15,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step166672 : Forces 17 181 18 [1,3,0,12,0,9,16,17,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175588⟩, True.intro⟩, step175589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166673 : Forces 17 181 18 [1,3,0,12,0,9,16,0,10,14,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143930 : Forces 17 181 17 [1,3,0,12,0,9,16,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166670⟩, True.intro⟩, step166671⟩, True.intro⟩, True.intro⟩, step166672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143931 : Forces 17 181 17 [1,3,0,12,0,9,0,16,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 10000 [(645,p 0x42835841ab1ad51728e622394834618830c2),(323,p 0x109ad61120e61a314824418820c2),(322,p 0xe738529418c6)] ?_
  decide +kernel

theorem step143932 : Forces 17 181 17 [1,3,0,12,0,9,0,0,10,14,8,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113579 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143928⟩, True.intro⟩, step143929⟩, True.intro⟩, step143930⟩, step143931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113580 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,14,8,0,15,6,5,2] [] Required := by
  refine priced 42 [(3,p 0x10a0c58d62863125d728e622394834618830c2),(1,p 0x3663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step90351 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113575⟩, True.intro⟩, step113576⟩, True.intro⟩, step113577⟩, step113578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113579⟩, step113580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113581 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step113582 : Forces 17 181 16 [1,3,15,12,0,9,0,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step113583 : Forces 17 181 16 [1,3,0,12,15,9,0,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac20d59b314932b94730939439c834618830c2),(416,p 0x2141ac1ed59931492ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step143933 : Forces 17 181 17 [1,3,0,12,0,9,15,0,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143934 : Forces 17 181 17 [1,3,16,12,0,9,15,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10a0d6106acd98a49729071283111ca40c51862883142),(1072,p 0x84d6b0b96a49321071a2948),(2142,p 0x14a508420294a)] ?_
  decide +kernel

theorem step143935 : Forces 17 181 17 [1,3,0,12,16,9,15,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b968389418420a34618830c2)] ?_
  decide +kernel

theorem step166674 : Forces 17 181 18 [1,3,0,12,0,9,15,16,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166675 : Forces 17 181 18 [1,3,17,12,0,9,15,16,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(667,p 0x42835841ab3262922d4814a3911ca40c51862883142),(166,p 0x2141ac20d599314916a40f18a40a51852882942)] ?_
  decide +kernel

theorem step166676 : Forces 17 181 18 [1,3,0,12,17,9,15,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step175591 : Forces 17 181 19 [1,3,0,12,0,9,15,16,10,17,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175592 : Forces 17 181 19 [1,3,18,12,0,9,15,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175593 : Forces 17 181 19 [1,3,0,12,18,9,15,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step175594 : Forces 17 181 19 [1,3,0,12,0,9,15,16,10,17,8,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step166677 : Forces 17 181 18 [1,3,0,12,0,9,15,16,10,17,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175592⟩, True.intro⟩, step175593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166678 : Forces 17 181 18 [1,3,0,12,0,9,15,16,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 31 ?_
  decide +kernel

theorem step143936 : Forces 17 181 17 [1,3,0,12,0,9,15,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166675⟩, True.intro⟩, step166676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166677⟩, True.intro⟩, True.intro⟩, step166678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143937 : Forces 17 181 17 [1,3,0,12,0,9,15,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143938 : Forces 17 181 17 [1,3,0,12,0,9,15,0,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113584 : Forces 17 181 16 [1,3,0,12,0,9,15,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143934⟩, True.intro⟩, step143935⟩, True.intro⟩, True.intro⟩, step143936⟩, True.intro⟩, step143937⟩, True.intro⟩, True.intro⟩, step143938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113585 : Forces 17 181 16 [1,3,0,12,0,9,0,15,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 125 [(7,p 0x2141ac20d59b314918a41728e622394834618830c2),(2,p 0x2141ac20d599314916a41524e622394834618830c2),(1,p 0x2141ac1cd599314916a41324e61e31482c518828c2),(8,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step113586 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,15,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106ac6b5465724e622394834618830c2),(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step113587 : Forces 17 181 16 [1,3,0,12,0,9,0,0,10,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step90352 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113582⟩, True.intro⟩, step113583⟩, True.intro⟩, step113584⟩, step113585⟩, True.intro⟩, step113586⟩, True.intro⟩, True.intro⟩, step113587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90353 : Forces 17 181 15 [1,3,0,12,0,9,0,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(256,p 0x21418b3662925d524e622394834618830c2),(257,p 0x21418b3262925d524e622394834618830c2),(256,p 0x21418b3262925d524e61e39482c518828c2),(257,p 0x19318b2e5a924d11ce61a314824418820c2),(1795,p 0x294a2239ce)] ?_
  decide +kernel

theorem step71672 : Forces 17 181 14 [1,3,0,12,0,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90347⟩, True.intro⟩, step90348⟩, True.intro⟩, step90349⟩, step90350⟩, True.intro⟩, step90351⟩, True.intro⟩, step90352⟩, step90353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53587 : Forces 17 181 13 [1,3,0,12,0,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71672
  decide +kernel

theorem step53588 : Forces 17 181 13 [1,3,0,0,12,9,0,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

end Pure17L181
