import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87858 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step87859 : Forces 17 181 15 [1,3,14,12,0,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step87860 : Forces 17 181 15 [1,3,0,12,14,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b314932b94730939439c834618830c2),(371,p 0x430a0c59b31492eb94730839439c834618830c2),(185,p 0x4309cc59931492ea92730839439c834618830c2),(185,p 0x216cc62cc96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step108373 : Forces 17 181 16 [1,3,0,12,0,8,14,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108374 : Forces 17 181 16 [1,3,15,12,0,8,14,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step108375 : Forces 17 181 16 [1,3,0,12,15,8,14,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10c2831664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step136595 : Forces 17 181 17 [1,3,0,12,0,8,14,15,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step136596 : Forces 17 181 17 [1,3,16,12,0,8,14,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x861418b3262922d4814a3911ca40c51862883142),(870,p 0x42d98c5972d491a2948),(1522,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step136597 : Forces 17 181 17 [1,3,0,12,16,8,14,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430a0c59b314916a40b51c528c34618830c2),(555,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step136598 : Forces 17 181 17 [1,3,0,12,0,8,14,15,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136599 : Forces 17 181 17 [1,3,0,12,0,8,14,15,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136600 : Forces 17 181 17 [1,3,0,12,0,8,14,15,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108376 : Forces 17 181 16 [1,3,0,12,0,8,14,15,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136596⟩, True.intro⟩, step136597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136598⟩, True.intro⟩, step136599⟩, step136600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136601 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136602 : Forces 17 181 17 [1,3,16,12,0,8,14,0,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071a3148)] ?_
  decide +kernel

theorem step136603 : Forces 17 181 17 [1,3,0,12,16,8,14,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step160869 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,15,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step160870 : Forces 17 181 18 [1,3,17,12,0,8,14,16,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x10b66316318a1e3148)] ?_
  decide +kernel

theorem step160871 : Forces 17 181 18 [1,3,0,12,17,8,14,16,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160872 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,15,9,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160873 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,15,9,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136604 : Forces 17 181 17 [1,3,0,12,0,8,14,16,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160870⟩, True.intro⟩, step160871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160872⟩, step160873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136605 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136606 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,15,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108377 : Forces 17 181 16 [1,3,0,12,0,8,14,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136602⟩, True.intro⟩, step136603⟩, True.intro⟩, True.intro⟩, step136604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136605⟩, step136606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136607 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136608 : Forces 17 181 17 [1,3,16,12,0,8,14,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(313,p 0x10a0d6106acc98a49729071283111ca40c51862883142),(1249,p 0x84d6b0b96a49321071a2948),(2188,p 0x14a508420294a)] ?_
  decide +kernel

theorem step136609 : Forces 17 181 17 [1,3,0,12,16,8,14,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160874 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step173415 : Forces 17 181 19 [1,3,17,12,0,8,14,16,10,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step173416 : Forces 17 181 19 [1,3,17,12,18,8,14,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step177093 : Forces 17 181 20 [1,3,17,12,0,8,14,16,10,18,9,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177094 : Forces 17 181 20 [1,3,17,12,19,8,14,16,10,18,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step177095 : Forces 17 181 20 [1,3,17,12,0,8,14,16,10,18,9,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step173417 : Forces 17 181 19 [1,3,17,12,0,8,14,16,10,18,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173418 : Forces 17 181 19 [1,3,17,12,0,8,14,16,10,0,9,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step160875 : Forces 17 181 18 [1,3,17,12,0,8,14,16,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173417⟩, True.intro⟩, True.intro⟩, step173418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160876 : Forces 17 181 18 [1,3,0,12,17,8,14,16,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314916a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step160877 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160878 : Forces 17 181 18 [1,3,0,12,0,8,14,16,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136610 : Forces 17 181 17 [1,3,0,12,0,8,14,16,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160875⟩, True.intro⟩, step160876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160877⟩, True.intro⟩, True.intro⟩, step160878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160879 : Forces 17 181 18 [1,3,0,12,0,8,14,0,10,16,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173419 : Forces 17 181 19 [1,3,17,12,0,8,14,0,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step173420 : Forces 17 181 19 [1,3,17,12,18,8,14,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step173421 : Forces 17 181 19 [1,3,17,12,0,8,14,18,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step173422 : Forces 17 181 19 [1,3,17,12,0,8,14,0,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step160880 : Forces 17 181 18 [1,3,17,12,0,8,14,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173420⟩, True.intro⟩, True.intro⟩, step173421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160881 : Forces 17 181 18 [1,3,0,12,17,8,14,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173423 : Forces 17 181 19 [1,3,0,12,0,8,14,17,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173424 : Forces 17 181 19 [1,3,18,12,0,8,14,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173425 : Forces 17 181 19 [1,3,0,12,18,8,14,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step173426 : Forces 17 181 19 [1,3,0,12,0,8,14,17,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160882 : Forces 17 181 18 [1,3,0,12,0,8,14,17,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173424⟩, True.intro⟩, step173425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160883 : Forces 17 181 18 [1,3,0,12,0,8,14,0,10,16,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136611 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160880⟩, True.intro⟩, step160881⟩, True.intro⟩, True.intro⟩, step160882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136612 : Forces 17 181 17 [1,3,0,12,0,8,14,0,10,0,9,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108378 : Forces 17 181 16 [1,3,0,12,0,8,14,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136608⟩, True.intro⟩, step136609⟩, True.intro⟩, True.intro⟩, step136610⟩, True.intro⟩, step136611⟩, True.intro⟩, True.intro⟩, step136612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108379 : Forces 17 181 16 [1,3,0,12,0,8,14,0,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step87861 : Forces 17 181 15 [1,3,0,12,0,8,14,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108374⟩, True.intro⟩, step108375⟩, True.intro⟩, True.intro⟩, step108376⟩, True.intro⟩, step108377⟩, True.intro⟩, step108378⟩, step108379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108380 : Forces 17 181 16 [1,3,0,12,0,8,0,14,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step108381 : Forces 17 181 16 [1,3,15,12,0,8,0,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step108382 : Forces 17 181 16 [1,3,0,12,15,8,0,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c520b94730939439c834618830c2),(208,p 0x2185062cc98a48b520a92730839439c834618830c2),(417,p 0x10b6631664b52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step136613 : Forces 17 181 17 [1,3,0,12,0,8,15,14,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step136614 : Forces 17 181 17 [1,3,16,12,0,8,15,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x861418b3262922d4814a3911ca40c51862883142),(870,p 0x42d98c5972d491a2948),(1522,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step136615 : Forces 17 181 17 [1,3,0,12,16,8,15,14,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step136616 : Forces 17 181 17 [1,3,0,12,0,8,15,14,10,16,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(334,p 0x10ba6316318a1e314824418820c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step160884 : Forces 17 181 18 [1,3,0,12,0,8,15,14,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160885 : Forces 17 181 18 [1,3,17,12,0,8,15,14,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step160886 : Forces 17 181 18 [1,3,0,12,17,8,15,14,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173427 : Forces 17 181 19 [1,3,0,12,0,8,15,14,10,17,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173428 : Forces 17 181 19 [1,3,18,12,0,8,15,14,10,17,9,16,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac1e3148)] ?_
  decide +kernel

theorem step173429 : Forces 17 181 19 [1,3,0,12,18,8,15,14,10,17,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173430 : Forces 17 181 19 [1,3,0,12,0,8,15,14,10,17,9,16,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160887 : Forces 17 181 18 [1,3,0,12,0,8,15,14,10,17,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173428⟩, True.intro⟩, step173429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160888 : Forces 17 181 18 [1,3,0,12,0,8,15,14,10,0,9,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136617 : Forces 17 181 17 [1,3,0,12,0,8,15,14,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160885⟩, True.intro⟩, step160886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160887⟩, True.intro⟩, True.intro⟩, step160888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136618 : Forces 17 181 17 [1,3,0,12,0,8,15,14,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108383 : Forces 17 181 16 [1,3,0,12,0,8,15,14,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136614⟩, True.intro⟩, step136615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136616⟩, True.intro⟩, step136617⟩, step136618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108384 : Forces 17 181 16 [1,3,0,12,0,8,0,14,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step108385 : Forces 17 181 16 [1,3,0,12,0,8,0,14,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108386 : Forces 17 181 16 [1,3,0,12,0,8,0,14,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10a0c59d314916a41728e626414834618830c2),(303,p 0x10a0c599314916a41524e622394834618830c2),(303,p 0x109ac5992d4916a41324e61e314824418820c2),(454,p 0xe98c5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step87862 : Forces 17 181 15 [1,3,0,12,0,8,0,14,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108381⟩, True.intro⟩, step108382⟩, True.intro⟩, step108383⟩, True.intro⟩, True.intro⟩, step108384⟩, True.intro⟩, step108385⟩, step108386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108387 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step108388 : Forces 17 181 16 [1,3,15,12,0,8,0,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step108389 : Forces 17 181 16 [1,3,0,12,15,8,0,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108390 : Forces 17 181 16 [1,3,0,12,0,8,15,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step136619 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c41728e626394834618830c2),(4,p 0x10c28316358a18c49728e622394834618830c2),(12,p 0x10c27316358a18c49524e622394834518828c2),(8,p 0x85b318b18c51320e61e294824418820c2),(4,p 0xdb26316447398314a1c318818c2),(2,p 0xd98c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step136620 : Forces 17 181 17 [1,3,16,12,0,8,0,15,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c5911ce61a2948)] ?_
  decide +kernel

theorem step136621 : Forces 17 181 17 [1,3,0,12,16,8,0,15,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136622 : Forces 17 181 17 [1,3,0,12,0,8,16,15,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136623 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136624 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,14,9,0,16,6,5,2] [] Required := by
  refine priced 42 [(3,p 0x428316358a18c49728e622394834618830c2),(1,p 0xd98c5911ce61a294824418820c2)] ?_
  decide +kernel

theorem step108391 : Forces 17 181 16 [1,3,0,12,0,8,0,15,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136620⟩, True.intro⟩, step136621⟩, True.intro⟩, step136622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136623⟩, step136624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108392 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,14,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108393 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,14,9,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c58d62863125d728e622394834618830c2),(333,p 0x3a631655320e61a314824418820c2)] ?_
  decide +kernel

theorem step87863 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108388⟩, True.intro⟩, step108389⟩, True.intro⟩, step108390⟩, step108391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108392⟩, step108393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108394 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step108395 : Forces 17 181 16 [1,3,15,12,0,8,0,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step108396 : Forces 17 181 16 [1,3,0,12,15,8,0,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step108397 : Forces 17 181 16 [1,3,0,12,0,8,15,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step136625 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step136626 : Forces 17 181 17 [1,3,16,12,0,8,0,15,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0d6106acc98a48b520a9273111ca40c51862883142),(333,p 0x109cd6192d4914a41320e61a3148),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step136627 : Forces 17 181 17 [1,3,0,12,16,8,0,15,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step160889 : Forces 17 181 18 [1,3,0,12,0,8,16,15,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160890 : Forces 17 181 18 [1,3,17,12,0,8,16,15,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x42835841ab3262922d4814a3911ca40c51862883142),(555,p 0x2139ac325a9229481e3148)] ?_
  decide +kernel

theorem step160891 : Forces 17 181 18 [1,3,0,12,17,8,16,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step173431 : Forces 17 181 19 [1,3,0,12,0,8,16,15,10,17,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step177096 : Forces 17 181 20 [1,3,18,12,0,8,16,15,10,17,9,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177097 : Forces 17 181 20 [1,3,18,12,19,8,16,15,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step177098 : Forces 17 181 20 [1,3,18,12,0,8,16,15,10,17,9,14,19,6,5,2] [] Required := by
  refine collision 2 4 12 15 30 ?_
  decide +kernel

theorem step173432 : Forces 17 181 19 [1,3,18,12,0,8,16,15,10,17,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173433 : Forces 17 181 19 [1,3,0,12,18,8,16,15,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173434 : Forces 17 181 19 [1,3,0,12,0,8,16,15,10,17,9,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160892 : Forces 17 181 18 [1,3,0,12,0,8,16,15,10,17,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173432⟩, True.intro⟩, step173433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160893 : Forces 17 181 18 [1,3,0,12,0,8,16,15,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step136628 : Forces 17 181 17 [1,3,0,12,0,8,16,15,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160890⟩, True.intro⟩, step160891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160892⟩, True.intro⟩, True.intro⟩, step160893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136629 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136630 : Forces 17 181 17 [1,3,0,12,0,8,0,15,10,0,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step108398 : Forces 17 181 16 [1,3,0,12,0,8,0,15,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136626⟩, True.intro⟩, step136627⟩, True.intro⟩, step136628⟩, True.intro⟩, True.intro⟩, step136629⟩, True.intro⟩, True.intro⟩, step136630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136631 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,15,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136632 : Forces 17 181 17 [1,3,16,12,0,8,0,0,10,15,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa32a9273111ca40c51862883142)] ?_
  decide +kernel

theorem step136633 : Forces 17 181 17 [1,3,0,12,16,8,0,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136634 : Forces 17 181 17 [1,3,0,12,0,8,16,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step136635 : Forces 17 181 17 [1,3,0,12,0,8,0,16,10,15,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab1ad51728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step136636 : Forces 17 181 17 [1,3,0,12,0,8,0,0,10,15,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x65728e626394834618830c2),(4,p 0x5d728e622394834618830c2),(12,p 0x5d524e622394834518828c2),(8,p 0x55320e61e294824418820c2),(4,p 0x11447398314a1c318818c2),(2,p 0x44739c294a1c318818c2)] ?_
  decide +kernel

theorem step108399 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136632⟩, True.intro⟩, step136633⟩, True.intro⟩, step136634⟩, step136635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108400 : Forces 17 181 16 [1,3,0,12,0,8,0,0,10,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step87864 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108395⟩, True.intro⟩, step108396⟩, True.intro⟩, step108397⟩, step108398⟩, True.intro⟩, step108399⟩, True.intro⟩, True.intro⟩, step108400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87865 : Forces 17 181 15 [1,3,0,12,0,8,0,0,10,0,9,0,14,6,5,2] [] Required := by
  refine priced 73 [(4,p 0x21418b3662925d728e622394834618830c2),(1,p 0x21398b325a925d320e61e31482c418820c2),(3,p 0x1d318b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step71361 : Forces 17 181 14 [1,3,0,12,0,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87859⟩, True.intro⟩, step87860⟩, True.intro⟩, step87861⟩, step87862⟩, True.intro⟩, step87863⟩, True.intro⟩, step87864⟩, step87865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52525 : Forces 17 181 13 [1,3,0,12,0,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71361
  decide +kernel

theorem step52526 : Forces 17 181 13 [1,3,0,0,12,8,0,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(394,p 0x861418b36629265728e612728f34618830c2),(99,p 0x861418b3662925d524e612728f34618830c2),(158,p 0x8613d8b3262925d524e612728f34618830c2),(197,p 0x859318b2e5a924d11ce60e728b1c318818c2),(533,p 0x3ac98c59729492678e730b1c318818c2),(79,p 0x14a50739c2108),(118,p 0x39ce)] ?_
  decide +kernel

end Pure17L181
