import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89026 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step89027 : Forces 17 181 15 [1,3,14,0,0,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step110746 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110747 : Forces 17 181 16 [1,3,15,14,0,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step139811 : Forces 17 181 17 [1,3,0,14,15,9,12,0,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step139812 : Forces 17 181 17 [1,3,16,14,15,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(313,p 0x10c2831664c524b948389418420a),(937,p 0x85b318b325a9254941c420c),(312,p 0x42d98c5992d49264a0e)] ?_
  decide +kernel

theorem step139813 : Forces 17 181 17 [1,3,0,14,15,9,12,16,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139814 : Forces 17 181 17 [1,3,0,14,15,9,12,0,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step139815 : Forces 17 181 17 [1,3,0,14,15,9,12,0,8,0,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x8506b0835664c524b96838a4184a0a34618830c2),(416,p 0x8506b0835664c524b9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step139816 : Forces 17 181 17 [1,3,0,14,15,9,12,0,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110748 : Forces 17 181 16 [1,3,0,14,15,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139813⟩, True.intro⟩, step139814⟩, True.intro⟩, step139815⟩, step139816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110749 : Forces 17 181 16 [1,3,0,14,0,9,12,15,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(190,p 0x2185062cd98a48c5205a8e294626414834618830c2),(191,p 0x2185062cc98a48b5205a8e294626394834618830c2),(857,p 0x85d318b325a9229481e314824418820c2),(95,p 0xdb263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step139817 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step139818 : Forces 17 181 17 [1,3,16,14,0,9,12,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step139819 : Forces 17 181 17 [1,3,0,14,16,9,12,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139820 : Forces 17 181 17 [1,3,0,14,0,9,12,16,8,15,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a1e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step163360 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,15,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163361 : Forces 17 181 18 [1,3,17,14,0,9,12,0,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163362 : Forces 17 181 18 [1,3,0,14,17,9,12,0,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163363 : Forces 17 181 18 [1,3,0,14,0,9,12,17,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163364 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,15,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139821 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163361⟩, True.intro⟩, step163362⟩, True.intro⟩, True.intro⟩, step163363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139822 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,15,10,0,16,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x426b16318a2a4a0e21061e314824418820c2),(834,p 0x1d318b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110750 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139818⟩, True.intro⟩, step139819⟩, True.intro⟩, True.intro⟩, step139820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139821⟩, step139822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139823 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139824 : Forces 17 181 17 [1,3,16,14,0,9,12,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step139825 : Forces 17 181 17 [1,3,0,14,16,9,12,0,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step163365 : Forces 17 181 18 [1,3,0,14,0,9,12,16,8,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163366 : Forces 17 181 18 [1,3,17,14,0,9,12,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163367 : Forces 17 181 18 [1,3,0,14,17,9,12,16,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c3c618830c2)] ?_
  decide +kernel

theorem step163368 : Forces 17 181 18 [1,3,0,14,0,9,12,16,8,17,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163369 : Forces 17 181 18 [1,3,0,14,0,9,12,16,8,0,10,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step139826 : Forces 17 181 17 [1,3,0,14,0,9,12,16,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163366⟩, True.intro⟩, step163367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163368⟩, True.intro⟩, True.intro⟩, step163369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163370 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,16,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163371 : Forces 17 181 18 [1,3,17,14,0,9,12,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step163372 : Forces 17 181 18 [1,3,0,14,17,9,12,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step163373 : Forces 17 181 18 [1,3,0,14,0,9,12,17,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163374 : Forces 17 181 18 [1,3,0,14,0,9,12,0,8,16,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139827 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,16,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163371⟩, True.intro⟩, step163372⟩, True.intro⟩, True.intro⟩, step163373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139828 : Forces 17 181 17 [1,3,0,14,0,9,12,0,8,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110751 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139824⟩, True.intro⟩, step139825⟩, True.intro⟩, True.intro⟩, step139826⟩, True.intro⟩, step139827⟩, True.intro⟩, True.intro⟩, step139828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110752 : Forces 17 181 16 [1,3,0,14,0,9,12,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89028 : Forces 17 181 15 [1,3,0,14,0,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110747⟩, True.intro⟩, step110748⟩, True.intro⟩, True.intro⟩, step110749⟩, True.intro⟩, step110750⟩, True.intro⟩, step110751⟩, step110752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110753 : Forces 17 181 16 [1,3,0,0,14,9,12,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110754 : Forces 17 181 16 [1,3,15,0,14,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step139829 : Forces 17 181 17 [1,3,0,15,14,9,12,0,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step139830 : Forces 17 181 17 [1,3,16,15,14,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step139831 : Forces 17 181 17 [1,3,0,15,14,9,12,16,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step163375 : Forces 17 181 18 [1,3,0,15,14,9,12,0,8,16,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163376 : Forces 17 181 18 [1,3,17,15,14,9,12,0,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163377 : Forces 17 181 18 [1,3,0,15,14,9,12,17,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step174233 : Forces 17 181 19 [1,3,0,15,14,9,12,0,8,16,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174234 : Forces 17 181 19 [1,3,18,15,14,9,12,0,8,16,10,17,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 51 ?_
  decide +kernel

theorem step174235 : Forces 17 181 19 [1,3,0,15,14,9,12,18,8,16,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174236 : Forces 17 181 19 [1,3,0,15,14,9,12,0,8,16,10,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step163378 : Forces 17 181 18 [1,3,0,15,14,9,12,0,8,16,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163379 : Forces 17 181 18 [1,3,0,15,14,9,12,0,8,16,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step139832 : Forces 17 181 17 [1,3,0,15,14,9,12,0,8,16,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163378⟩, step163379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139833 : Forces 17 181 17 [1,3,0,15,14,9,12,0,8,0,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x8506b0835664c524b96838a4184a0a34618830c2),(416,p 0x8506b0835664c524b9483894184a0a34618830c2)] ?_
  decide +kernel

theorem step139834 : Forces 17 181 17 [1,3,0,15,14,9,12,0,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110755 : Forces 17 181 16 [1,3,0,15,14,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139831⟩, True.intro⟩, step139832⟩, True.intro⟩, step139833⟩, step139834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110756 : Forces 17 181 16 [1,3,0,0,14,9,12,15,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step110757 : Forces 17 181 16 [1,3,0,0,14,9,12,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step110758 : Forces 17 181 16 [1,3,0,0,14,9,12,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(370,p 0x1ad69729491084091c318818c2)] ?_
  decide +kernel

theorem step110759 : Forces 17 181 16 [1,3,0,0,14,9,12,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89029 : Forces 17 181 15 [1,3,0,0,14,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110754⟩, step110755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110756⟩, True.intro⟩, step110757⟩, True.intro⟩, step110758⟩, step110759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89030 : Forces 17 181 15 [1,3,0,0,0,9,12,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(513,p 0x10ba631664b52452903cd24418820c2),(256,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step110760 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step110761 : Forces 17 181 16 [1,3,15,0,0,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step139835 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step139836 : Forces 17 181 17 [1,3,16,15,0,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step163380 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163381 : Forces 17 181 18 [1,3,17,15,16,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step163382 : Forces 17 181 18 [1,3,0,15,16,9,12,17,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step174237 : Forces 17 181 19 [1,3,0,15,16,9,12,0,8,14,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174238 : Forces 17 181 19 [1,3,18,15,16,9,12,0,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174239 : Forces 17 181 19 [1,3,0,15,16,9,12,18,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step174240 : Forces 17 181 19 [1,3,0,15,16,9,12,0,8,14,10,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163383 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,14,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163384 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,14,10,0,17,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step139837 : Forces 17 181 17 [1,3,0,15,16,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163383⟩, step163384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139838 : Forces 17 181 17 [1,3,0,15,0,9,12,16,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step163385 : Forces 17 181 18 [1,3,0,15,0,9,12,0,8,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163386 : Forces 17 181 18 [1,3,17,15,0,9,12,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step163387 : Forces 17 181 18 [1,3,0,15,17,9,12,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174241 : Forces 17 181 19 [1,3,0,15,0,9,12,17,8,14,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174242 : Forces 17 181 19 [1,3,18,15,0,9,12,17,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174243 : Forces 17 181 19 [1,3,0,15,18,9,12,17,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step174244 : Forces 17 181 19 [1,3,0,15,0,9,12,17,8,14,10,16,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step163388 : Forces 17 181 18 [1,3,0,15,0,9,12,17,8,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174242⟩, True.intro⟩, step174243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163389 : Forces 17 181 18 [1,3,0,15,0,9,12,0,8,14,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step139839 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163386⟩, True.intro⟩, step163387⟩, True.intro⟩, True.intro⟩, step163388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139840 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,14,10,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110762 : Forces 17 181 16 [1,3,0,15,0,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139836⟩, True.intro⟩, step139837⟩, True.intro⟩, True.intro⟩, step139838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139839⟩, step139840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110763 : Forces 17 181 16 [1,3,0,0,15,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110764 : Forces 17 181 16 [1,3,0,0,0,9,12,15,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac50c62463104cf34618830c2),(555,p 0x216cc62c63143cb24418820c2)] ?_
  decide +kernel

theorem step139841 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139842 : Forces 17 181 17 [1,3,16,0,0,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163390 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163391 : Forces 17 181 18 [1,3,17,16,0,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174245 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174246 : Forces 17 181 19 [1,3,18,16,17,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174247 : Forces 17 181 19 [1,3,0,16,17,9,12,18,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step174248 : Forces 17 181 19 [1,3,0,16,17,9,12,0,8,14,10,15,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step163392 : Forces 17 181 18 [1,3,0,16,17,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163393 : Forces 17 181 18 [1,3,0,16,0,9,12,17,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163394 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 32 ?_
  decide +kernel

theorem step139843 : Forces 17 181 17 [1,3,0,16,0,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163391⟩, True.intro⟩, step163392⟩, True.intro⟩, True.intro⟩, step163393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139844 : Forces 17 181 17 [1,3,0,0,16,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139845 : Forces 17 181 17 [1,3,0,0,0,9,12,16,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139846 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,14,10,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110765 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139842⟩, step139843⟩, step139844⟩, True.intro⟩, True.intro⟩, step139845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110766 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,14,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89031 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110761⟩, step110762⟩, step110763⟩, True.intro⟩, True.intro⟩, step110764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110765⟩, step110766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110767 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110768 : Forces 17 181 16 [1,3,15,0,0,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step139847 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139848 : Forces 17 181 17 [1,3,16,15,0,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step163395 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163396 : Forces 17 181 18 [1,3,17,15,16,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163397 : Forces 17 181 18 [1,3,0,15,16,9,12,17,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163398 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step163399 : Forces 17 181 18 [1,3,0,15,16,9,12,0,8,0,10,14,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 37 ?_
  decide +kernel

theorem step139849 : Forces 17 181 17 [1,3,0,15,16,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163397⟩, True.intro⟩, step163398⟩, True.intro⟩, True.intro⟩, step163399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139850 : Forces 17 181 17 [1,3,0,15,0,9,12,16,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139851 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,16,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step139852 : Forces 17 181 17 [1,3,0,15,0,9,12,0,8,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110769 : Forces 17 181 16 [1,3,0,15,0,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139848⟩, True.intro⟩, step139849⟩, True.intro⟩, True.intro⟩, step139850⟩, True.intro⟩, step139851⟩, True.intro⟩, True.intro⟩, step139852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110770 : Forces 17 181 16 [1,3,0,0,15,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step139853 : Forces 17 181 17 [1,3,0,0,0,9,12,15,8,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step139854 : Forces 17 181 17 [1,3,16,0,0,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a162108)] ?_
  decide +kernel

theorem step163400 : Forces 17 181 18 [1,3,0,16,0,9,12,15,8,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163401 : Forces 17 181 18 [1,3,17,16,0,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step163402 : Forces 17 181 18 [1,3,0,16,17,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step163403 : Forces 17 181 18 [1,3,0,16,0,9,12,15,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step163404 : Forces 17 181 18 [1,3,0,16,0,9,12,15,8,0,10,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step139855 : Forces 17 181 17 [1,3,0,16,0,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163401⟩, True.intro⟩, step163402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163403⟩, True.intro⟩, True.intro⟩, step163404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139856 : Forces 17 181 17 [1,3,0,0,16,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc5245a902d4714a30f34618830c2),(370,p 0xd6b4b94a4891c318818c2)] ?_
  decide +kernel

theorem step139857 : Forces 17 181 17 [1,3,0,0,0,9,12,15,8,16,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step139858 : Forces 17 181 17 [1,3,0,0,0,9,12,15,8,0,10,14,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step110771 : Forces 17 181 16 [1,3,0,0,0,9,12,15,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139854⟩, step139855⟩, step139856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139857⟩, True.intro⟩, True.intro⟩, step139858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139859 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139860 : Forces 17 181 17 [1,3,16,0,0,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163405 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,15,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163406 : Forces 17 181 18 [1,3,17,16,0,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step163407 : Forces 17 181 18 [1,3,0,16,17,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step163408 : Forces 17 181 18 [1,3,0,16,0,9,12,17,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163409 : Forces 17 181 18 [1,3,0,16,0,9,12,0,8,15,10,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step139861 : Forces 17 181 17 [1,3,0,16,0,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163406⟩, True.intro⟩, step163407⟩, True.intro⟩, True.intro⟩, step163408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139862 : Forces 17 181 17 [1,3,0,0,16,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139863 : Forces 17 181 17 [1,3,0,0,0,9,12,16,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139864 : Forces 17 181 17 [1,3,0,0,0,9,12,0,8,15,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step110772 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139860⟩, step139861⟩, step139862⟩, True.intro⟩, True.intro⟩, step139863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110773 : Forces 17 181 16 [1,3,0,0,0,9,12,0,8,0,10,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89032 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110768⟩, step110769⟩, step110770⟩, True.intro⟩, True.intro⟩, step110771⟩, True.intro⟩, step110772⟩, True.intro⟩, True.intro⟩, step110773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89033 : Forces 17 181 15 [1,3,0,0,0,9,12,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x21398b325a9254941c4a0c3cd24418820c2),(342,p 0x1d318b2e5a9254941c4a0c3cd24418820c2),(1196,p 0xd98c5972d4926420e34b1c318818c2),(428,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step71507 : Forces 17 181 14 [1,3,0,0,0,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89027⟩, step89028⟩, step89029⟩, True.intro⟩, True.intro⟩, step89030⟩, True.intro⟩, step89031⟩, True.intro⟩, step89032⟩, step89033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53040 : Forces 17 181 13 [1,3,0,0,0,9,12,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71507
  decide +kernel

theorem step53041 : Forces 17 181 13 [1,3,0,0,0,9,0,12,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(635,p 0x861418b36629231482e51cc4cf34618830c2),(317,p 0x85b318b2e5a9229482641cc34b24418820c2),(159,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step89034 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624cae51cc4cf34618830c2),(4,p 0x861418b1ac50c624bae51cc44f34618830c2),(12,p 0x861398b1ac50c624baa49cc44f34518828c2),(8,p 0x42d98c58c628aa641cc3cb24418820c2),(4,p 0x1b64c62c8a239cc3491c318818c2),(2,p 0x1b318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89035 : Forces 17 181 15 [1,3,14,0,0,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step110774 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step110775 : Forces 17 181 16 [1,3,15,14,0,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step139865 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318932b94730939439c834618830c2),(4,p 0x2185062c6b1431892eb94730839439c834618830c2),(12,p 0x2184e62c6b1431892ea92730839439c834518828c2),(8,p 0x85b318b18c5154c839839ca24418820c2),(4,p 0x1b64c62c8a239cc1c318818c2),(2,p 0x1b318c2239ce1c318818c2)] ?_
  decide +kernel

theorem step139866 : Forces 17 181 17 [1,3,16,14,15,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step163410 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163411 : Forces 17 181 18 [1,3,17,14,15,9,16,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163412 : Forces 17 181 18 [1,3,0,14,15,9,16,17,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163413 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,12,10,17,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42835841ab1cd50d6a4c96838a4184a0a34618830c2),(1429,p 0xe6b44a101c318818c2)] ?_
  decide +kernel

theorem step163414 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,12,10,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step139867 : Forces 17 181 17 [1,3,0,14,15,9,16,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163413⟩, step163414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139868 : Forces 17 181 17 [1,3,0,14,15,9,0,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139869 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139870 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110776 : Forces 17 181 16 [1,3,0,14,15,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139867⟩, step139868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139869⟩, step139870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139871 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step139872 : Forces 17 181 17 [1,3,16,14,0,9,15,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step139873 : Forces 17 181 17 [1,3,0,14,16,9,15,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step139874 : Forces 17 181 17 [1,3,0,14,0,9,15,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step163415 : Forces 17 181 18 [1,3,0,14,0,9,15,0,8,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163416 : Forces 17 181 18 [1,3,17,14,0,9,15,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163417 : Forces 17 181 18 [1,3,0,14,17,9,15,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174249 : Forces 17 181 19 [1,3,0,14,0,9,15,17,8,12,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174250 : Forces 17 181 19 [1,3,18,14,0,9,15,17,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174251 : Forces 17 181 19 [1,3,0,14,18,9,15,17,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 32 ?_
  decide +kernel

theorem step174252 : Forces 17 181 19 [1,3,0,14,0,9,15,17,8,12,10,16,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step163418 : Forces 17 181 18 [1,3,0,14,0,9,15,17,8,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174250⟩, True.intro⟩, step174251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163419 : Forces 17 181 18 [1,3,0,14,0,9,15,0,8,12,10,16,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step139875 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163416⟩, True.intro⟩, step163417⟩, True.intro⟩, True.intro⟩, step163418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139876 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110777 : Forces 17 181 16 [1,3,0,14,0,9,15,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139872⟩, True.intro⟩, step139873⟩, True.intro⟩, True.intro⟩, step139874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139875⟩, step139876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110778 : Forces 17 181 16 [1,3,0,14,0,9,0,15,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(294,p 0x2185062c7314358918c41728e626394834618830c2),(196,p 0x2185062c6b14318918c41728e626394834618830c2),(490,p 0x85b318b18c51320e61e314824418820c2),(98,p 0x42c98c5911ce61a294824418820c2),(197,p 0xdb263163c7398314a1c318818c2)] ?_
  decide +kernel

theorem step110779 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x2141ac20d58f6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265728e622394834618830c2),(981,p 0x1ad6933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step110780 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c59062873126572ce626414834618830c2),(1000,p 0x3663165511ce61a314824418820c2),(667,p 0x631844739c294a)] ?_
  decide +kernel

theorem step89036 : Forces 17 181 15 [1,3,0,14,0,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110775⟩, True.intro⟩, step110776⟩, True.intro⟩, step110777⟩, step110778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110779⟩, step110780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89037 : Forces 17 181 15 [1,3,0,0,14,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286b1265728e612728f34618830c2),(416,p 0x216cc62c631455320e60e728d24418820c2),(834,p 0x759318b2678e730b1c318818c2),(416,p 0x739c2108)] ?_
  decide +kernel

theorem step110781 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step110782 : Forces 17 181 16 [1,3,15,0,0,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step139877 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step139878 : Forces 17 181 17 [1,3,16,15,0,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163420 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163421 : Forces 17 181 18 [1,3,17,15,16,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163422 : Forces 17 181 18 [1,3,0,15,16,9,14,17,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163423 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,10,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163424 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,10,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step139879 : Forces 17 181 17 [1,3,0,15,16,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163423⟩, step163424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139880 : Forces 17 181 17 [1,3,0,15,0,9,14,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 30 ?_
  decide +kernel

theorem step139881 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,10,16,0,6,5,2] [] Required := by
  refine priced 10003 [(208,p 0x10a0d6106ac835441a932620e2d062a49483c718838c2),(209,p 0x10a0d6106ac735435a9325a0e2d0626394834618830c2),(1250,p 0x1cd689420314a1c318818c2),(208,p 0x1ad689420314a1c318818c2)] ?_
  decide +kernel

theorem step139882 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110783 : Forces 17 181 16 [1,3,0,15,0,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139878⟩, True.intro⟩, step139879⟩, True.intro⟩, True.intro⟩, step139880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139881⟩, step139882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110784 : Forces 17 181 16 [1,3,0,0,15,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c73143189325a0e290612828f34618830c2),(476,p 0x1f64c62c990838b1c318818c2),(953,p 0x759318b12840b1c318818c2)] ?_
  decide +kernel

theorem step110785 : Forces 17 181 16 [1,3,0,0,0,9,14,15,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110786 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d5906a8735264b41c5a0c4cf34618830c2),(1429,p 0xd6b44a103491c318818c2),(476,p 0x162108)] ?_
  decide +kernel

theorem step110787 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b26420e34b1c318818c2)] ?_
  decide +kernel

theorem step89038 : Forces 17 181 15 [1,3,0,0,0,9,14,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110782⟩, step110783⟩, step110784⟩, True.intro⟩, True.intro⟩, step110785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110786⟩, step110787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89039 : Forces 17 181 15 [1,3,0,0,0,9,0,14,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step89040 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42835841ab20d50e6a4cae59cc4cf34618830c2),(1429,p 0xd6b499e39cc3491c318818c2),(476,p 0x1ce7162108)] ?_
  decide +kernel

theorem step89041 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,10,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71508 : Forces 17 181 14 [1,3,0,0,0,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89035⟩, step89036⟩, step89037⟩, True.intro⟩, step89038⟩, step89039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89040⟩, step89041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53042 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71508
  decide +kernel

end Pure17L181
