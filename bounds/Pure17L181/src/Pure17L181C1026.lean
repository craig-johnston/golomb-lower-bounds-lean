import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89250 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step89251 : Forces 17 181 15 [1,3,14,0,0,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step111194 : Forces 17 181 16 [1,3,0,14,0,10,12,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111195 : Forces 17 181 16 [1,3,15,14,0,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step140441 : Forces 17 181 17 [1,3,0,14,15,10,12,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140442 : Forces 17 181 17 [1,3,16,14,15,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140443 : Forces 17 181 17 [1,3,0,14,15,10,12,16,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step140444 : Forces 17 181 17 [1,3,0,14,15,10,12,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step140445 : Forces 17 181 17 [1,3,0,14,15,10,12,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step140446 : Forces 17 181 17 [1,3,0,14,15,10,12,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111196 : Forces 17 181 16 [1,3,0,14,15,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140443⟩, True.intro⟩, step140444⟩, True.intro⟩, step140445⟩, step140446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140447 : Forces 17 181 17 [1,3,0,14,0,10,12,15,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step140448 : Forces 17 181 17 [1,3,16,14,0,10,12,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a528294a)] ?_
  decide +kernel

theorem step140449 : Forces 17 181 17 [1,3,0,14,16,10,12,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step140450 : Forces 17 181 17 [1,3,0,14,0,10,12,15,8,16,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c58d6286312318826394834618830c2),(416,p 0x10ba6316318a1e314824418820c2),(417,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step163819 : Forces 17 181 18 [1,3,0,14,0,10,12,15,8,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163820 : Forces 17 181 18 [1,3,17,14,0,10,12,15,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step163821 : Forces 17 181 18 [1,3,0,14,17,10,12,15,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step163822 : Forces 17 181 18 [1,3,0,14,0,10,12,15,8,17,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163823 : Forces 17 181 18 [1,3,0,14,0,10,12,15,8,0,9,16,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step140451 : Forces 17 181 17 [1,3,0,14,0,10,12,15,8,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163820⟩, True.intro⟩, step163821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163822⟩, True.intro⟩, True.intro⟩, step163823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140452 : Forces 17 181 17 [1,3,0,14,0,10,12,15,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111197 : Forces 17 181 16 [1,3,0,14,0,10,12,15,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140448⟩, True.intro⟩, step140449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140450⟩, True.intro⟩, step140451⟩, step140452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140453 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140454 : Forces 17 181 17 [1,3,16,14,0,10,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step163824 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,15,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163825 : Forces 17 181 18 [1,3,17,14,16,10,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x216cc62c631454941c420c),(1,p 0x859318b26420e)] ?_
  decide +kernel

theorem step163826 : Forces 17 181 18 [1,3,0,14,16,10,12,17,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step163827 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,15,9,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163828 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,15,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140455 : Forces 17 181 17 [1,3,0,14,16,10,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163827⟩, step163828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140456 : Forces 17 181 17 [1,3,0,14,0,10,12,16,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step163829 : Forces 17 181 18 [1,3,0,14,0,10,12,0,8,15,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163830 : Forces 17 181 18 [1,3,17,14,0,10,12,0,8,15,9,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step174416 : Forces 17 181 19 [1,3,0,14,17,10,12,0,8,15,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174417 : Forces 17 181 19 [1,3,18,14,17,10,12,0,8,15,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step174418 : Forces 17 181 19 [1,3,0,14,17,10,12,18,8,15,9,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step174419 : Forces 17 181 19 [1,3,0,14,17,10,12,0,8,15,9,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163831 : Forces 17 181 18 [1,3,0,14,17,10,12,0,8,15,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163832 : Forces 17 181 18 [1,3,0,14,0,10,12,17,8,15,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163833 : Forces 17 181 18 [1,3,0,14,0,10,12,0,8,15,9,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step140457 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,15,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163830⟩, True.intro⟩, step163831⟩, True.intro⟩, True.intro⟩, step163832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140458 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,15,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111198 : Forces 17 181 16 [1,3,0,14,0,10,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140454⟩, True.intro⟩, step140455⟩, True.intro⟩, True.intro⟩, step140456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140457⟩, step140458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140459 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step163834 : Forces 17 181 18 [1,3,16,14,0,10,12,0,8,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d071483131ca40c51862883142),(4,p 0x10a0d6106acd98a4972d071483111ca40c51862883142),(12,p 0x10a0d60e6acd98a49729071283111ca40c51852882942),(8,p 0x109ad6192d492a4a0e21061e2948),(4,p 0x35ad2e529244841c314a),(2,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step163835 : Forces 17 181 18 [1,3,16,14,17,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b07b5664c524b948389418420a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step174420 : Forces 17 181 19 [1,3,16,14,0,10,12,17,8,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174421 : Forces 17 181 19 [1,3,16,14,18,10,12,17,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d6106acc98a48b520528e),(2500,p 0x5294)] ?_
  decide +kernel

theorem step174422 : Forces 17 181 19 [1,3,16,14,0,10,12,17,8,18,9,15,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac1a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step174423 : Forces 17 181 19 [1,3,16,14,0,10,12,17,8,0,9,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step163836 : Forces 17 181 18 [1,3,16,14,0,10,12,17,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174422⟩, True.intro⟩, True.intro⟩, step174423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163837 : Forces 17 181 18 [1,3,16,14,0,10,12,0,8,17,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step163838 : Forces 17 181 18 [1,3,16,14,0,10,12,0,8,0,9,15,17,6,5,2] [] Required := by
  refine collision 2 4 12 16 30 ?_
  decide +kernel

theorem step140460 : Forces 17 181 17 [1,3,16,14,0,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163835⟩, True.intro⟩, True.intro⟩, step163836⟩, True.intro⟩, step163837⟩, True.intro⟩, True.intro⟩, step163838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163839 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163840 : Forces 17 181 18 [1,3,17,14,16,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a),(1667,p 0xa5284210)] ?_
  decide +kernel

theorem step163841 : Forces 17 181 18 [1,3,0,14,16,10,12,17,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step163842 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,17,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step163843 : Forces 17 181 18 [1,3,0,14,16,10,12,0,8,0,9,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140461 : Forces 17 181 17 [1,3,0,14,16,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163841⟩, True.intro⟩, step163842⟩, True.intro⟩, True.intro⟩, step163843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140462 : Forces 17 181 17 [1,3,0,14,0,10,12,16,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140463 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,16,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step140464 : Forces 17 181 17 [1,3,0,14,0,10,12,0,8,0,9,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111199 : Forces 17 181 16 [1,3,0,14,0,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140460⟩, True.intro⟩, step140461⟩, True.intro⟩, True.intro⟩, step140462⟩, True.intro⟩, step140463⟩, True.intro⟩, True.intro⟩, step140464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111200 : Forces 17 181 16 [1,3,0,14,0,10,12,0,8,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89252 : Forces 17 181 15 [1,3,0,14,0,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111195⟩, True.intro⟩, step111196⟩, True.intro⟩, True.intro⟩, step111197⟩, True.intro⟩, step111198⟩, True.intro⟩, step111199⟩, step111200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111201 : Forces 17 181 16 [1,3,0,0,14,10,12,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step111202 : Forces 17 181 16 [1,3,15,0,14,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step140465 : Forces 17 181 17 [1,3,0,15,14,10,12,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140466 : Forces 17 181 17 [1,3,16,15,14,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140467 : Forces 17 181 17 [1,3,0,15,14,10,12,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step140468 : Forces 17 181 17 [1,3,0,15,14,10,12,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step163844 : Forces 17 181 18 [1,3,0,15,14,10,12,0,8,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163845 : Forces 17 181 18 [1,3,17,15,14,10,12,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step163846 : Forces 17 181 18 [1,3,0,15,14,10,12,17,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163847 : Forces 17 181 18 [1,3,0,15,14,10,12,0,8,17,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163848 : Forces 17 181 18 [1,3,0,15,14,10,12,0,8,0,9,16,17,6,5,2] [] Required := by
  refine collision 3 6 11 14 39 ?_
  decide +kernel

theorem step140469 : Forces 17 181 17 [1,3,0,15,14,10,12,0,8,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163846⟩, True.intro⟩, step163847⟩, True.intro⟩, True.intro⟩, step163848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140470 : Forces 17 181 17 [1,3,0,15,14,10,12,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111203 : Forces 17 181 16 [1,3,0,15,14,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140467⟩, True.intro⟩, step140468⟩, True.intro⟩, step140469⟩, step140470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111204 : Forces 17 181 16 [1,3,0,0,14,10,12,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(666,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step111205 : Forces 17 181 16 [1,3,0,0,14,10,12,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step111206 : Forces 17 181 16 [1,3,0,0,14,10,12,0,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step111207 : Forces 17 181 16 [1,3,0,0,14,10,12,0,8,0,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step89253 : Forces 17 181 15 [1,3,0,0,14,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111202⟩, step111203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111204⟩, True.intro⟩, step111205⟩, True.intro⟩, step111206⟩, step111207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89254 : Forces 17 181 15 [1,3,0,0,0,10,12,14,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step89255 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step111208 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step111209 : Forces 17 181 16 [1,3,15,0,0,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step140471 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140472 : Forces 17 181 17 [1,3,16,15,0,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step163849 : Forces 17 181 18 [1,3,0,15,16,10,12,0,8,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step174424 : Forces 17 181 19 [1,3,17,15,16,10,12,0,8,0,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step174425 : Forces 17 181 19 [1,3,17,15,16,10,12,18,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step174426 : Forces 17 181 19 [1,3,17,15,16,10,12,0,8,18,9,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step174427 : Forces 17 181 19 [1,3,17,15,16,10,12,0,8,0,9,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163850 : Forces 17 181 18 [1,3,17,15,16,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174425⟩, True.intro⟩, step174426⟩, True.intro⟩, True.intro⟩, step174427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163851 : Forces 17 181 18 [1,3,0,15,16,10,12,17,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step163852 : Forces 17 181 18 [1,3,0,15,16,10,12,0,8,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step163853 : Forces 17 181 18 [1,3,0,15,16,10,12,0,8,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step140473 : Forces 17 181 17 [1,3,0,15,16,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163851⟩, True.intro⟩, step163852⟩, True.intro⟩, True.intro⟩, step163853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163854 : Forces 17 181 18 [1,3,0,15,0,10,12,16,8,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163855 : Forces 17 181 18 [1,3,17,15,0,10,12,16,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step163856 : Forces 17 181 18 [1,3,0,15,17,10,12,16,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step174428 : Forces 17 181 19 [1,3,0,15,0,10,12,16,8,17,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174429 : Forces 17 181 19 [1,3,18,15,0,10,12,16,8,17,9,14,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 36 ?_
  decide +kernel

theorem step174430 : Forces 17 181 19 [1,3,0,15,18,10,12,16,8,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step174431 : Forces 17 181 19 [1,3,0,15,0,10,12,16,8,17,9,14,18,6,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step163857 : Forces 17 181 18 [1,3,0,15,0,10,12,16,8,17,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174429⟩, True.intro⟩, step174430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163858 : Forces 17 181 18 [1,3,0,15,0,10,12,16,8,0,9,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step140474 : Forces 17 181 17 [1,3,0,15,0,10,12,16,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163855⟩, True.intro⟩, step163856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163857⟩, True.intro⟩, True.intro⟩, step163858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163859 : Forces 17 181 18 [1,3,0,15,0,10,12,0,8,16,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163860 : Forces 17 181 18 [1,3,17,15,0,10,12,0,8,16,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step163861 : Forces 17 181 18 [1,3,0,15,17,10,12,0,8,16,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163862 : Forces 17 181 18 [1,3,0,15,0,10,12,17,8,16,9,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step163863 : Forces 17 181 18 [1,3,0,15,0,10,12,0,8,16,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step140475 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,16,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163860⟩, True.intro⟩, step163861⟩, True.intro⟩, True.intro⟩, step163862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140476 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,0,9,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111210 : Forces 17 181 16 [1,3,0,15,0,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140472⟩, True.intro⟩, step140473⟩, True.intro⟩, True.intro⟩, step140474⟩, True.intro⟩, step140475⟩, True.intro⟩, True.intro⟩, step140476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140477 : Forces 17 181 17 [1,3,0,0,15,10,12,0,8,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140478 : Forces 17 181 17 [1,3,16,0,15,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step163864 : Forces 17 181 18 [1,3,0,16,15,10,12,0,8,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163865 : Forces 17 181 18 [1,3,17,16,15,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step163866 : Forces 17 181 18 [1,3,0,16,15,10,12,17,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163867 : Forces 17 181 18 [1,3,0,16,15,10,12,0,8,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step163868 : Forces 17 181 18 [1,3,0,16,15,10,12,0,8,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step140479 : Forces 17 181 17 [1,3,0,16,15,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163866⟩, True.intro⟩, step163867⟩, True.intro⟩, True.intro⟩, step163868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140480 : Forces 17 181 17 [1,3,0,0,15,10,12,16,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc5245a902d4714a30f34618830c2),(370,p 0xd6b4b94a4891c318818c2)] ?_
  decide +kernel

theorem step140481 : Forces 17 181 17 [1,3,0,0,15,10,12,0,8,16,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step140482 : Forces 17 181 17 [1,3,0,0,15,10,12,0,8,0,9,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111211 : Forces 17 181 16 [1,3,0,0,15,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140478⟩, step140479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140480⟩, True.intro⟩, step140481⟩, True.intro⟩, True.intro⟩, step140482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111212 : Forces 17 181 16 [1,3,0,0,0,10,12,15,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step111213 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,15,9,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step111214 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step89256 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111209⟩, step111210⟩, step111211⟩, True.intro⟩, True.intro⟩, step111212⟩, True.intro⟩, step111213⟩, True.intro⟩, True.intro⟩, step111214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89257 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x21398b325a9254941c4a0c3cd24418820c2),(342,p 0x1d318b2e5a9254941c4a0c3cd24418820c2),(1196,p 0xd98c5972d4926420e34b1c318818c2),(428,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step71535 : Forces 17 181 14 [1,3,0,0,0,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89251⟩, step89252⟩, step89253⟩, True.intro⟩, True.intro⟩, step89254⟩, True.intro⟩, step89255⟩, True.intro⟩, step89256⟩, step89257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53139 : Forces 17 181 13 [1,3,0,0,0,10,12,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71535
  decide +kernel

theorem step53140 : Forces 17 181 13 [1,3,0,0,0,10,0,12,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(635,p 0x861418b36629231482e51cc4cf34618830c2),(317,p 0x85b318b2e5a9229482641cc34b24418820c2),(159,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step89258 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624cae51cc4cf34618830c2),(4,p 0x861418b1ac50c624bae51cc44f34618830c2),(12,p 0x861398b1ac50c624baa49cc44f34518828c2),(8,p 0x42d98c58c628aa641cc3cb24418820c2),(4,p 0x1b64c62c8a239cc3491c318818c2),(2,p 0x1b318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89259 : Forces 17 181 15 [1,3,14,0,0,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step111215 : Forces 17 181 16 [1,3,0,14,0,10,0,0,8,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step111216 : Forces 17 181 16 [1,3,15,14,0,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step111217 : Forces 17 181 16 [1,3,0,14,15,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step140483 : Forces 17 181 17 [1,3,0,14,0,10,15,0,8,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140484 : Forces 17 181 17 [1,3,16,14,0,10,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140485 : Forces 17 181 17 [1,3,0,14,16,10,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x861418b1cc50d624c96838a4184a0a34618830c2),(416,p 0x216cc62c631454941c420c24418820c2),(834,p 0x1d64c62c4a101c318818c2)] ?_
  decide +kernel

theorem step140486 : Forces 17 181 17 [1,3,0,14,0,10,15,16,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(98,p 0x430a0c5906287312318826414834618830c2),(294,p 0x430a0c58d6286312318826394834618830c2),(883,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step140487 : Forces 17 181 17 [1,3,0,14,0,10,15,0,8,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140488 : Forces 17 181 17 [1,3,0,14,0,10,15,0,8,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step111218 : Forces 17 181 16 [1,3,0,14,0,10,15,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140484⟩, True.intro⟩, step140485⟩, True.intro⟩, True.intro⟩, step140486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140487⟩, step140488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111219 : Forces 17 181 16 [1,3,0,14,0,10,0,15,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(294,p 0x2185062c7314358918c41728e626394834618830c2),(196,p 0x2185062c6b14318918c41728e626394834618830c2),(490,p 0x85b318b18c51320e61e314824418820c2),(98,p 0x42c98c5911ce61a294824418820c2),(197,p 0xdb263163c7398314a1c318818c2)] ?_
  decide +kernel

theorem step111220 : Forces 17 181 16 [1,3,0,14,0,10,0,0,8,12,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x2141ac20d58f6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265728e622394834618830c2),(981,p 0x1ad6933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step111221 : Forces 17 181 16 [1,3,0,14,0,10,0,0,8,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step89260 : Forces 17 181 15 [1,3,0,14,0,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111216⟩, True.intro⟩, step111217⟩, True.intro⟩, step111218⟩, step111219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111220⟩, step111221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89261 : Forces 17 181 15 [1,3,0,0,14,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286b1265728e612728f34618830c2),(416,p 0x216cc62c631455320e60e728d24418820c2),(834,p 0x759318b2678e730b1c318818c2),(416,p 0x739c2108)] ?_
  decide +kernel

theorem step89262 : Forces 17 181 15 [1,3,0,0,0,10,14,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286b1264b41c520c4cf34618830c2),(416,p 0x216cc62c631454941c420c3cd24418820c2),(834,p 0x1d64c62c4a103491c318818c2),(416,p 0x162108)] ?_
  decide +kernel

theorem step89263 : Forces 17 181 15 [1,3,0,0,0,10,0,14,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(49,p 0x430a0c58f6286b1231882e51cc4cf34618830c2),(535,p 0x430a0c58d628631231882e51cc4cf34618830c2),(292,p 0x10b66316318a2641cc3cb24418820c2),(146,p 0x859318b2239cc34b24318818c2),(219,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step89264 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,9,14,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89265 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,9,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71536 : Forces 17 181 14 [1,3,0,0,0,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89259⟩, step89260⟩, step89261⟩, True.intro⟩, step89262⟩, step89263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89264⟩, step89265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53141 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71536
  decide +kernel

theorem step89266 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,0,9,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89267 : Forces 17 181 15 [1,3,14,0,0,10,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5111ce7162108)] ?_
  decide +kernel

theorem step89268 : Forces 17 181 15 [1,3,0,14,0,10,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42835841ab36629265728e622394834618830c2),(133,p 0x42835839ab3262925d324e61e31482c518828c2),(267,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89269 : Forces 17 181 15 [1,3,0,0,14,10,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab36629265728e612728f34618830c2),(185,p 0x42835841ab3662925d524e610728f34618830c2),(278,p 0x1ad69729492278e73091c318818c2),(92,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step111222 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,0,9,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step111223 : Forces 17 181 16 [1,3,15,0,0,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step140489 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,0,9,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140490 : Forces 17 181 17 [1,3,16,15,0,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step140491 : Forces 17 181 17 [1,3,0,15,16,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 9998 [(577,p 0x8506b083566cc524c96838a4184a0a34618830c2),(192,p 0x8506b083566cc524b948389418420a34618830c2),(577,p 0xa52818c6)] ?_
  decide +kernel

theorem step140492 : Forces 17 181 17 [1,3,0,15,0,10,14,16,8,0,9,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140493 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,16,9,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step140494 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,0,9,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111224 : Forces 17 181 16 [1,3,0,15,0,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140490⟩, True.intro⟩, step140491⟩, True.intro⟩, True.intro⟩, step140492⟩, True.intro⟩, step140493⟩, True.intro⟩, True.intro⟩, step140494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111225 : Forces 17 181 16 [1,3,0,0,15,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(185,p 0x2141ac20d59b31492e520e250610828f34618830c2),(370,p 0x1ad69529491084091c318818c2)] ?_
  decide +kernel

theorem step111226 : Forces 17 181 16 [1,3,0,0,0,10,14,15,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 9999 [(620,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(155,p 0x8506b06b5664c52452903cd24418820c2),(310,p 0x35ad2a52922c91c318818c2),(233,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step111227 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,15,9,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step111228 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,0,9,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 14 21 ?_
  decide +kernel

theorem step89270 : Forces 17 181 15 [1,3,0,0,0,10,14,0,8,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111223⟩, step111224⟩, step111225⟩, True.intro⟩, True.intro⟩, step111226⟩, True.intro⟩, step111227⟩, True.intro⟩, True.intro⟩, step111228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89271 : Forces 17 181 15 [1,3,0,0,0,10,0,14,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 9999 [(637,p 0x42835841ab36629231482e51cc4cf34618830c2),(127,p 0x42835839ab3262922d482649cc3cd24418820c2),(446,p 0x1ad68a52839ce2c91c318818c2),(255,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step89272 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,14,9,12,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89273 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,0,9,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71537 : Forces 17 181 14 [1,3,0,0,0,10,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89267⟩, step89268⟩, step89269⟩, True.intro⟩, step89270⟩, step89271⟩, True.intro⟩, step89272⟩, True.intro⟩, True.intro⟩, step89273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53142 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,9,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71537
  decide +kernel

theorem step53143 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,9,0,12,6,5,2] [] Required := by
  refine priced 9999 [(167,p 0x4283166cc524baa51cc4cf34618830c2),(166,p 0x4283166cc524baa49cc44f2c518828c2),(500,p 0x42731664b524aa649cc3cd24418820c2),(1167,p 0x63185ca52499e39cc34b1c318818c2),(500,p 0x44739c2108)] ?_
  decide +kernel

theorem step53144 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53145 : Forces 17 181 13 [1,3,12,0,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

end Pure17L181
