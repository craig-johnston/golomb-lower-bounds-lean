import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89154 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step89155 : Forces 17 181 15 [1,3,14,0,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step110991 : Forces 17 181 16 [1,3,0,14,0,12,9,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110992 : Forces 17 181 16 [1,3,15,14,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step140153 : Forces 17 181 17 [1,3,0,14,15,12,9,0,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140154 : Forces 17 181 17 [1,3,16,14,15,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step140155 : Forces 17 181 17 [1,3,0,14,15,12,9,16,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430a0c59b314916a40b51c528c34618830c2),(555,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step163640 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,16,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163641 : Forces 17 181 18 [1,3,17,14,15,12,9,0,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step163642 : Forces 17 181 18 [1,3,0,14,15,12,9,17,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step163643 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,16,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step163644 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,16,10,0,17,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x213d8b18c50c624b948389418420a2c518828c2),(385,p 0x3663164c941c420c24418820c2),(128,p 0x1b318b26420e24418820c2)] ?_
  decide +kernel

theorem step140156 : Forces 17 181 17 [1,3,0,14,15,12,9,0,8,16,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163643⟩, step163644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163645 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,0,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163646 : Forces 17 181 18 [1,3,17,14,15,12,9,0,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163647 : Forces 17 181 18 [1,3,0,14,15,12,9,17,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163648 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,17,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step163649 : Forces 17 181 18 [1,3,0,14,15,12,9,0,8,0,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step140157 : Forces 17 181 17 [1,3,0,14,15,12,9,0,8,0,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163647⟩, True.intro⟩, step163648⟩, True.intro⟩, True.intro⟩, step163649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140158 : Forces 17 181 17 [1,3,0,14,15,12,9,0,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110993 : Forces 17 181 16 [1,3,0,14,15,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140155⟩, True.intro⟩, step140156⟩, True.intro⟩, step140157⟩, step140158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110994 : Forces 17 181 16 [1,3,0,14,0,12,9,15,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x10c2731664c5245a9029472239482c518828c2),(666,p 0x85b318b325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step140159 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140160 : Forces 17 181 17 [1,3,16,14,0,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step163650 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,15,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163651 : Forces 17 181 18 [1,3,17,14,16,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163652 : Forces 17 181 18 [1,3,0,14,16,12,9,17,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163653 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,15,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163654 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,15,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140161 : Forces 17 181 17 [1,3,0,14,16,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163653⟩, step163654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140162 : Forces 17 181 17 [1,3,0,14,0,12,9,16,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step163655 : Forces 17 181 18 [1,3,0,14,0,12,9,0,8,15,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163656 : Forces 17 181 18 [1,3,17,14,0,12,9,0,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174319 : Forces 17 181 19 [1,3,0,14,17,12,9,0,8,15,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174320 : Forces 17 181 19 [1,3,18,14,17,12,9,0,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174321 : Forces 17 181 19 [1,3,0,14,17,12,9,18,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174322 : Forces 17 181 19 [1,3,0,14,17,12,9,0,8,15,10,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163657 : Forces 17 181 18 [1,3,0,14,17,12,9,0,8,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163658 : Forces 17 181 18 [1,3,0,14,0,12,9,17,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163659 : Forces 17 181 18 [1,3,0,14,0,12,9,0,8,15,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step140163 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163656⟩, True.intro⟩, step163657⟩, True.intro⟩, True.intro⟩, step163658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140164 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,15,10,0,16,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x426b16318a2a4a0e21061e314824418820c2),(834,p 0x1d318b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110995 : Forces 17 181 16 [1,3,0,14,0,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140160⟩, True.intro⟩, step140161⟩, True.intro⟩, True.intro⟩, step140162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140163⟩, step140164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140165 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140166 : Forces 17 181 17 [1,3,16,14,0,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step163660 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163661 : Forces 17 181 18 [1,3,17,14,16,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163662 : Forces 17 181 18 [1,3,0,14,16,12,9,17,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163663 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,17,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163664 : Forces 17 181 18 [1,3,0,14,16,12,9,0,8,0,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140167 : Forces 17 181 17 [1,3,0,14,16,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163662⟩, True.intro⟩, step163663⟩, True.intro⟩, True.intro⟩, step163664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140168 : Forces 17 181 17 [1,3,0,14,0,12,9,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step163665 : Forces 17 181 18 [1,3,0,14,0,12,9,0,8,16,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163666 : Forces 17 181 18 [1,3,17,14,0,12,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step174323 : Forces 17 181 19 [1,3,0,14,17,12,9,0,8,16,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174324 : Forces 17 181 19 [1,3,18,14,17,12,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174325 : Forces 17 181 19 [1,3,0,14,17,12,9,18,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174326 : Forces 17 181 19 [1,3,0,14,17,12,9,0,8,16,10,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163667 : Forces 17 181 18 [1,3,0,14,17,12,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163668 : Forces 17 181 18 [1,3,0,14,0,12,9,17,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163669 : Forces 17 181 18 [1,3,0,14,0,12,9,0,8,16,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step140169 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163666⟩, True.intro⟩, step163667⟩, True.intro⟩, True.intro⟩, step163668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140170 : Forces 17 181 17 [1,3,0,14,0,12,9,0,8,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110996 : Forces 17 181 16 [1,3,0,14,0,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140166⟩, True.intro⟩, step140167⟩, True.intro⟩, True.intro⟩, step140168⟩, True.intro⟩, step140169⟩, True.intro⟩, True.intro⟩, step140170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110997 : Forces 17 181 16 [1,3,0,14,0,12,9,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89156 : Forces 17 181 15 [1,3,0,14,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110992⟩, True.intro⟩, step110993⟩, True.intro⟩, True.intro⟩, step110994⟩, True.intro⟩, step110995⟩, True.intro⟩, step110996⟩, step110997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110998 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110999 : Forces 17 181 16 [1,3,15,0,14,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step140171 : Forces 17 181 17 [1,3,0,15,14,12,9,0,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140172 : Forces 17 181 17 [1,3,16,15,14,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step140173 : Forces 17 181 17 [1,3,0,15,14,12,9,16,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x430a0c59b314918a40b51c528c3c718838c2),(667,p 0x2184e62cc98a48b520528e2c518828c2),(111,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step140174 : Forces 17 181 17 [1,3,0,15,14,12,9,0,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140175 : Forces 17 181 17 [1,3,0,15,14,12,9,0,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step140176 : Forces 17 181 17 [1,3,0,15,14,12,9,0,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111000 : Forces 17 181 16 [1,3,0,15,14,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140173⟩, True.intro⟩, step140174⟩, True.intro⟩, step140175⟩, step140176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111001 : Forces 17 181 16 [1,3,0,0,14,12,9,15,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b3262922d4814a38f2c518828c2),(834,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step140177 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140178 : Forces 17 181 17 [1,3,16,0,14,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step163670 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,15,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163671 : Forces 17 181 18 [1,3,17,16,14,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step163672 : Forces 17 181 18 [1,3,0,16,14,12,9,17,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163673 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,15,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step163674 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,15,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140179 : Forces 17 181 17 [1,3,0,16,14,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163673⟩, step163674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140180 : Forces 17 181 17 [1,3,0,0,14,12,9,16,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step140181 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,15,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step140182 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,15,10,0,16,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x85062c831435892e5a0e29061282913c618830c2),(3,p 0x64c62c990838b1c318818c2),(1,p 0x64c62c89083891c318818c2)] ?_
  decide +kernel

theorem step111002 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140178⟩, step140179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140181⟩, step140182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140183 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140184 : Forces 17 181 17 [1,3,16,0,14,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step163675 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163676 : Forces 17 181 18 [1,3,17,16,14,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163677 : Forces 17 181 18 [1,3,0,16,14,12,9,17,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163678 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,17,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163679 : Forces 17 181 18 [1,3,0,16,14,12,9,0,8,0,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140185 : Forces 17 181 17 [1,3,0,16,14,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163677⟩, True.intro⟩, step163678⟩, True.intro⟩, True.intro⟩, step163679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140186 : Forces 17 181 17 [1,3,0,0,14,12,9,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step140187 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140188 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step111003 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140184⟩, step140185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140186⟩, True.intro⟩, step140187⟩, True.intro⟩, True.intro⟩, step140188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111004 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,0,10,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89157 : Forces 17 181 15 [1,3,0,0,14,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110999⟩, step111000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111001⟩, True.intro⟩, step111002⟩, True.intro⟩, step111003⟩, step111004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89158 : Forces 17 181 15 [1,3,0,0,0,12,9,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(241,p 0x430a0c59b314918a40b51c528c4d134618830c2),(241,p 0x430a0c599314916a40b51c528c4cf34518828c2),(602,p 0x10ba631664b52452903cd24418820c2),(121,p 0x6d9318b2e52923491c318818c2),(241,p 0x1b64c62c52942c91c318818c2)] ?_
  decide +kernel

theorem step111005 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step111006 : Forces 17 181 16 [1,3,15,0,0,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step140189 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140190 : Forces 17 181 17 [1,3,16,15,0,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10b66316318a2a4a0e21061e2948),(1,p 0x42c98c59321071a2948)] ?_
  decide +kernel

theorem step163680 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163681 : Forces 17 181 18 [1,3,17,15,16,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step163682 : Forces 17 181 18 [1,3,0,15,16,12,9,17,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step174327 : Forces 17 181 19 [1,3,0,15,16,12,9,0,8,14,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174328 : Forces 17 181 19 [1,3,18,15,16,12,9,0,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174329 : Forces 17 181 19 [1,3,0,15,16,12,9,18,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174330 : Forces 17 181 19 [1,3,0,15,16,12,9,0,8,14,10,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163683 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,14,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163684 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,14,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140191 : Forces 17 181 17 [1,3,0,15,16,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163683⟩, step163684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140192 : Forces 17 181 17 [1,3,0,15,0,12,9,16,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step163685 : Forces 17 181 18 [1,3,0,15,0,12,9,0,8,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163686 : Forces 17 181 18 [1,3,17,15,0,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step163687 : Forces 17 181 18 [1,3,0,15,17,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 32 ?_
  decide +kernel

theorem step163688 : Forces 17 181 18 [1,3,0,15,0,12,9,17,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163689 : Forces 17 181 18 [1,3,0,15,0,12,9,0,8,14,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step140193 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163686⟩, True.intro⟩, step163687⟩, True.intro⟩, True.intro⟩, step163688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140194 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,14,10,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111007 : Forces 17 181 16 [1,3,0,15,0,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140190⟩, True.intro⟩, step140191⟩, True.intro⟩, True.intro⟩, step140192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140193⟩, step140194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140195 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140196 : Forces 17 181 17 [1,3,16,0,15,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step163690 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,14,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163691 : Forces 17 181 18 [1,3,17,16,15,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163692 : Forces 17 181 18 [1,3,0,16,15,12,9,17,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step163693 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,14,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step163694 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,14,10,0,17,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step140197 : Forces 17 181 17 [1,3,0,16,15,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163693⟩, step163694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140198 : Forces 17 181 17 [1,3,0,0,15,12,9,16,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step163695 : Forces 17 181 18 [1,3,0,0,15,12,9,0,8,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163696 : Forces 17 181 18 [1,3,17,0,15,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163697 : Forces 17 181 18 [1,3,0,17,15,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 32 ?_
  decide +kernel

theorem step163698 : Forces 17 181 18 [1,3,0,0,15,12,9,17,8,14,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163699 : Forces 17 181 18 [1,3,0,0,15,12,9,0,8,14,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290612828f34618830c2),(4,p 0x2e5a0e290610828f34618830c2),(12,p 0x2e520e250610828f34518828c2),(8,p 0x15250710830b24418820c2),(4,p 0x89083891c318818c2),(2,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step140199 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163696⟩, step163697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140200 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,14,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111008 : Forces 17 181 16 [1,3,0,0,15,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140196⟩, step140197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140199⟩, step140200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111009 : Forces 17 181 16 [1,3,0,0,0,12,9,15,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step140201 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step140202 : Forces 17 181 17 [1,3,16,0,0,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163700 : Forces 17 181 18 [1,3,0,16,0,12,9,0,8,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163701 : Forces 17 181 18 [1,3,17,16,0,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174331 : Forces 17 181 19 [1,3,0,16,17,12,9,0,8,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174332 : Forces 17 181 19 [1,3,18,16,17,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174333 : Forces 17 181 19 [1,3,0,16,17,12,9,18,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step174334 : Forces 17 181 19 [1,3,0,16,17,12,9,0,8,14,10,15,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step163702 : Forces 17 181 18 [1,3,0,16,17,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163703 : Forces 17 181 18 [1,3,0,16,0,12,9,17,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163704 : Forces 17 181 18 [1,3,0,16,0,12,9,0,8,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 32 ?_
  decide +kernel

theorem step140203 : Forces 17 181 17 [1,3,0,16,0,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163701⟩, True.intro⟩, step163702⟩, True.intro⟩, True.intro⟩, step163703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163705 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163706 : Forces 17 181 18 [1,3,17,0,16,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174335 : Forces 17 181 19 [1,3,0,17,16,12,9,0,8,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174336 : Forces 17 181 19 [1,3,18,17,16,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step174337 : Forces 17 181 19 [1,3,0,17,16,12,9,18,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step174338 : Forces 17 181 19 [1,3,0,17,16,12,9,0,8,14,10,15,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step163707 : Forces 17 181 18 [1,3,0,17,16,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163708 : Forces 17 181 18 [1,3,0,0,16,12,9,17,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163709 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,14,10,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140204 : Forces 17 181 17 [1,3,0,0,16,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163706⟩, step163707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140205 : Forces 17 181 17 [1,3,0,0,0,12,9,16,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step140206 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,14,10,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111010 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140202⟩, step140203⟩, step140204⟩, True.intro⟩, True.intro⟩, step140205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111011 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,14,10,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89159 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111006⟩, step111007⟩, step111008⟩, True.intro⟩, True.intro⟩, step111009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111010⟩, step111011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111012 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step111013 : Forces 17 181 16 [1,3,15,0,0,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step140207 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140208 : Forces 17 181 17 [1,3,16,15,0,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step163710 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163711 : Forces 17 181 18 [1,3,17,15,16,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163712 : Forces 17 181 18 [1,3,0,15,16,12,9,17,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step174339 : Forces 17 181 19 [1,3,0,15,16,12,9,0,8,17,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174340 : Forces 17 181 19 [1,3,18,15,16,12,9,0,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174341 : Forces 17 181 19 [1,3,0,15,16,12,9,18,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step174342 : Forces 17 181 19 [1,3,0,15,16,12,9,0,8,17,10,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163713 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,17,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163714 : Forces 17 181 18 [1,3,0,15,16,12,9,0,8,0,10,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140209 : Forces 17 181 17 [1,3,0,15,16,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163712⟩, True.intro⟩, step163713⟩, True.intro⟩, True.intro⟩, step163714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140210 : Forces 17 181 17 [1,3,0,15,0,12,9,16,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140211 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,16,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step140212 : Forces 17 181 17 [1,3,0,15,0,12,9,0,8,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111014 : Forces 17 181 16 [1,3,0,15,0,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140208⟩, True.intro⟩, step140209⟩, True.intro⟩, True.intro⟩, step140210⟩, True.intro⟩, step140211⟩, True.intro⟩, True.intro⟩, step140212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140213 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140214 : Forces 17 181 17 [1,3,16,0,15,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step163715 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163716 : Forces 17 181 18 [1,3,17,16,15,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163717 : Forces 17 181 18 [1,3,0,16,15,12,9,17,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step163718 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step163719 : Forces 17 181 18 [1,3,0,16,15,12,9,0,8,0,10,14,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step140215 : Forces 17 181 17 [1,3,0,16,15,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163717⟩, True.intro⟩, step163718⟩, True.intro⟩, True.intro⟩, step163719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140216 : Forces 17 181 17 [1,3,0,0,15,12,9,16,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140217 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,16,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step140218 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,0,10,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111015 : Forces 17 181 16 [1,3,0,0,15,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140214⟩, step140215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140216⟩, True.intro⟩, step140217⟩, True.intro⟩, True.intro⟩, step140218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111016 : Forces 17 181 16 [1,3,0,0,0,12,9,15,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step140219 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step140220 : Forces 17 181 17 [1,3,16,0,0,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step163720 : Forces 17 181 18 [1,3,0,16,0,12,9,0,8,15,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163721 : Forces 17 181 18 [1,3,17,16,0,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step163722 : Forces 17 181 18 [1,3,0,16,17,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step163723 : Forces 17 181 18 [1,3,0,16,0,12,9,17,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163724 : Forces 17 181 18 [1,3,0,16,0,12,9,0,8,15,10,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step140221 : Forces 17 181 17 [1,3,0,16,0,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163721⟩, True.intro⟩, step163722⟩, True.intro⟩, True.intro⟩, step163723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163725 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,15,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163726 : Forces 17 181 18 [1,3,17,0,16,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163727 : Forces 17 181 18 [1,3,0,17,16,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step163728 : Forces 17 181 18 [1,3,0,0,16,12,9,17,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163729 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,15,10,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140222 : Forces 17 181 17 [1,3,0,0,16,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163726⟩, step163727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140223 : Forces 17 181 17 [1,3,0,0,0,12,9,16,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140224 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,15,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step111017 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140220⟩, step140221⟩, step140222⟩, True.intro⟩, True.intro⟩, step140223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111018 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,0,10,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89160 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111013⟩, step111014⟩, step111015⟩, True.intro⟩, True.intro⟩, step111016⟩, True.intro⟩, step111017⟩, True.intro⟩, True.intro⟩, step111018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89161 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x21398b325a9254941c4a0c3cd24418820c2),(342,p 0x1d318b2e5a9254941c4a0c3cd24418820c2),(1196,p 0xd98c5972d4926420e34b1c318818c2),(428,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step71523 : Forces 17 181 14 [1,3,0,0,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89155⟩, step89156⟩, step89157⟩, True.intro⟩, True.intro⟩, step89158⟩, True.intro⟩, step89159⟩, True.intro⟩, step89160⟩, step89161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53085 : Forces 17 181 13 [1,3,0,0,0,12,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71523
  decide +kernel

theorem step53086 : Forces 17 181 13 [1,3,0,0,0,0,9,12,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(15,p 0x861418b366292314816a3954d134518828c2),(261,p 0x861418b326292314816a3954d134518828c2),(14,p 0x861418b326292314816a39344f2c518828c2),(479,p 0x861398b3262922d4816a39344f2c518828c2),(174,p 0x42d98c5992d4914a4133cb24418820c2),(101,p 0x216cc62cb94a4913cb24418820c2),(44,p 0x6d9318b14a50f2c91c318818c2),(297,p 0x1b318c14a50d2c91c318818c2),(44,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
