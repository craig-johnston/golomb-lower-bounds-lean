import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89018 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89019 : Forces 17 181 15 [1,3,14,12,0,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step89020 : Forces 17 181 15 [1,3,0,12,14,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x430a0c59b31492eb94730939439c834618830c2),(277,p 0x4309cc59931492ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step110718 : Forces 17 181 16 [1,3,0,12,0,9,14,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110719 : Forces 17 181 16 [1,3,15,12,0,9,14,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step110720 : Forces 17 181 16 [1,3,0,12,15,9,14,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10c283166cc524b96838a4184a0a34618830c2),(277,p 0x10c2731664c524b948389418420a34618830c2)] ?_
  decide +kernel

theorem step110721 : Forces 17 181 16 [1,3,0,12,0,9,14,15,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110722 : Forces 17 181 16 [1,3,0,12,0,9,14,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step139775 : Forces 17 181 17 [1,3,0,12,0,9,14,0,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139776 : Forces 17 181 17 [1,3,16,12,0,9,14,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 9998 [(256,p 0x10a0d6106acc98a49729071283111ca40c51862883142),(770,p 0x109ad6172d49264a0e21061a3148),(1025,p 0xf6b4b96a49321071a2948),(513,p 0x14a508420294a)] ?_
  decide +kernel

theorem step139777 : Forces 17 181 17 [1,3,0,12,16,9,14,0,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step163340 : Forces 17 181 18 [1,3,0,12,0,9,14,16,8,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174221 : Forces 17 181 19 [1,3,17,12,0,9,14,16,8,0,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174222 : Forces 17 181 19 [1,3,17,12,18,9,14,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step177236 : Forces 17 181 20 [1,3,17,12,0,9,14,16,8,18,10,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177237 : Forces 17 181 20 [1,3,17,12,19,9,14,16,8,18,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step177238 : Forces 17 181 20 [1,3,17,12,0,9,14,16,8,18,10,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step174223 : Forces 17 181 19 [1,3,17,12,0,9,14,16,8,18,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174224 : Forces 17 181 19 [1,3,17,12,0,9,14,16,8,0,10,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step163341 : Forces 17 181 18 [1,3,17,12,0,9,14,16,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174223⟩, True.intro⟩, True.intro⟩, step174224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163342 : Forces 17 181 18 [1,3,0,12,17,9,14,16,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step163343 : Forces 17 181 18 [1,3,0,12,0,9,14,16,8,17,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163344 : Forces 17 181 18 [1,3,0,12,0,9,14,16,8,0,10,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step139778 : Forces 17 181 17 [1,3,0,12,0,9,14,16,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163341⟩, True.intro⟩, step163342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163343⟩, True.intro⟩, True.intro⟩, step163344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163345 : Forces 17 181 18 [1,3,0,12,0,9,14,0,8,16,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step174225 : Forces 17 181 19 [1,3,17,12,0,9,14,0,8,16,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step174226 : Forces 17 181 19 [1,3,17,12,18,9,14,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 41 ?_
  decide +kernel

theorem step174227 : Forces 17 181 19 [1,3,17,12,0,9,14,18,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step174228 : Forces 17 181 19 [1,3,17,12,0,9,14,0,8,16,10,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step163346 : Forces 17 181 18 [1,3,17,12,0,9,14,0,8,16,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174226⟩, True.intro⟩, True.intro⟩, step174227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163347 : Forces 17 181 18 [1,3,0,12,17,9,14,0,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step163348 : Forces 17 181 18 [1,3,0,12,0,9,14,17,8,16,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163349 : Forces 17 181 18 [1,3,0,12,0,9,14,0,8,16,10,15,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139779 : Forces 17 181 17 [1,3,0,12,0,9,14,0,8,16,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163346⟩, True.intro⟩, step163347⟩, True.intro⟩, True.intro⟩, step163348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139780 : Forces 17 181 17 [1,3,0,12,0,9,14,0,8,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110723 : Forces 17 181 16 [1,3,0,12,0,9,14,0,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139776⟩, True.intro⟩, step139777⟩, True.intro⟩, True.intro⟩, step139778⟩, True.intro⟩, step139779⟩, True.intro⟩, True.intro⟩, step139780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110724 : Forces 17 181 16 [1,3,0,12,0,9,14,0,8,0,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89021 : Forces 17 181 15 [1,3,0,12,0,9,14,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110719⟩, True.intro⟩, step110720⟩, True.intro⟩, True.intro⟩, step110721⟩, True.intro⟩, step110722⟩, True.intro⟩, step110723⟩, step110724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110725 : Forces 17 181 16 [1,3,0,12,0,9,0,14,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step110726 : Forces 17 181 16 [1,3,15,12,0,9,0,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step110727 : Forces 17 181 16 [1,3,0,12,15,9,0,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9997 [(507,p 0x2185062cd98a48c520b94730939439c834618830c2),(145,p 0x2184f62cc98a48b520a92730839439c834618830c2),(290,p 0x10b6631664b52452904c839839ca24418820c2),(72,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step139781 : Forces 17 181 17 [1,3,0,12,0,9,15,14,8,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step139782 : Forces 17 181 17 [1,3,16,12,0,9,15,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(263,p 0x861418b3262922d4814a3911ca40c51862883142),(1053,p 0x85b318b2e5a9229481a3148),(789,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step139783 : Forces 17 181 17 [1,3,0,12,16,9,15,14,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 37 ?_
  decide +kernel

theorem step139784 : Forces 17 181 17 [1,3,0,12,0,9,15,14,8,16,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step163350 : Forces 17 181 18 [1,3,0,12,0,9,15,14,8,0,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step163351 : Forces 17 181 18 [1,3,17,12,0,9,15,14,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step163352 : Forces 17 181 18 [1,3,0,12,17,9,15,14,8,0,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163353 : Forces 17 181 18 [1,3,0,12,0,9,15,14,8,17,10,16,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8506b0835635aa26394834618830c2),(416,p 0x2139ac1e314824418820c2),(417,p 0x2135ac1e314824418820c2)] ?_
  decide +kernel

theorem step163354 : Forces 17 181 18 [1,3,0,12,0,9,15,14,8,0,10,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step139785 : Forces 17 181 17 [1,3,0,12,0,9,15,14,8,0,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163351⟩, True.intro⟩, step163352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163353⟩, True.intro⟩, True.intro⟩, step163354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139786 : Forces 17 181 17 [1,3,0,12,0,9,15,14,8,0,10,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step110728 : Forces 17 181 16 [1,3,0,12,0,9,15,14,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139782⟩, True.intro⟩, step139783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139784⟩, True.intro⟩, step139785⟩, step139786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110729 : Forces 17 181 16 [1,3,0,12,0,9,0,14,8,15,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(449,p 0x2185062c6b14318918c41728e626394834618830c2),(64,p 0x10c27316318a18c49524e622394834618830c2),(320,p 0x85d318b18c51320e61e314824418820c2),(321,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step139787 : Forces 17 181 17 [1,3,0,12,0,9,0,14,8,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step139788 : Forces 17 181 17 [1,3,16,12,0,9,0,14,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0xf6b4b94a4911ce61a2948)] ?_
  decide +kernel

theorem step139789 : Forces 17 181 17 [1,3,0,12,16,9,0,14,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139790 : Forces 17 181 17 [1,3,0,12,0,9,16,14,8,0,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139791 : Forces 17 181 17 [1,3,0,12,0,9,0,14,8,16,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab1ad51728e626394834618830c2),(555,p 0x109ad61320e61a314824418820c2)] ?_
  decide +kernel

theorem step139792 : Forces 17 181 17 [1,3,0,12,0,9,0,14,8,0,10,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step110730 : Forces 17 181 16 [1,3,0,12,0,9,0,14,8,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139788⟩, True.intro⟩, step139789⟩, True.intro⟩, step139790⟩, True.intro⟩, True.intro⟩, step139791⟩, True.intro⟩, True.intro⟩, step139792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110731 : Forces 17 181 16 [1,3,0,12,0,9,0,14,8,0,10,0,15,6,5,2] [] Required := by
  refine priced 102 [(3,p 0x10a0c59b314918a41728e626394834618830c2),(3,p 0x10a0c59b314916a41728e622394834618830c2),(1,p 0x109cc5992d4916a41324e61e314824418820c2),(4,p 0xd98c5972d4914a4111ce61a314824418820c2)] ?_
  decide +kernel

theorem step89022 : Forces 17 181 15 [1,3,0,12,0,9,0,14,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110726⟩, True.intro⟩, step110727⟩, True.intro⟩, step110728⟩, True.intro⟩, True.intro⟩, step110729⟩, True.intro⟩, step110730⟩, step110731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110732 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step110733 : Forces 17 181 16 [1,3,15,12,0,9,0,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step110734 : Forces 17 181 16 [1,3,0,12,15,9,0,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110735 : Forces 17 181 16 [1,3,0,12,0,9,15,0,8,14,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110736 : Forces 17 181 16 [1,3,0,12,0,9,0,15,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step139793 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139794 : Forces 17 181 17 [1,3,16,12,0,9,0,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step139795 : Forces 17 181 17 [1,3,0,12,16,9,0,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139796 : Forces 17 181 17 [1,3,0,12,0,9,16,0,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139797 : Forces 17 181 17 [1,3,0,12,0,9,0,16,8,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139798 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,14,10,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step110737 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139794⟩, True.intro⟩, step139795⟩, True.intro⟩, step139796⟩, step139797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110738 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,14,10,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c59062873126572ce626414834618830c2),(1000,p 0x3663165511ce61a314824418820c2),(667,p 0x631844739c294a)] ?_
  decide +kernel

theorem step89023 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110733⟩, True.intro⟩, step110734⟩, True.intro⟩, step110735⟩, step110736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110737⟩, step110738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110739 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step110740 : Forces 17 181 16 [1,3,15,12,0,9,0,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step110741 : Forces 17 181 16 [1,3,0,12,15,9,0,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step110742 : Forces 17 181 16 [1,3,0,12,0,9,15,0,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step139799 : Forces 17 181 17 [1,3,0,12,0,9,0,15,8,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step139800 : Forces 17 181 17 [1,3,16,12,0,9,0,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520992730f18a40a51852882942),(2,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step139801 : Forces 17 181 17 [1,3,0,12,16,9,0,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step163355 : Forces 17 181 18 [1,3,0,12,0,9,16,15,8,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174229 : Forces 17 181 19 [1,3,17,12,0,9,16,15,8,0,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174230 : Forces 17 181 19 [1,3,17,12,18,9,16,15,8,0,10,14,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step177239 : Forces 17 181 20 [1,3,17,12,0,9,16,15,8,18,10,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177240 : Forces 17 181 20 [1,3,17,12,19,9,16,15,8,18,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step177241 : Forces 17 181 20 [1,3,17,12,0,9,16,15,8,18,10,14,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step174231 : Forces 17 181 19 [1,3,17,12,0,9,16,15,8,18,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174232 : Forces 17 181 19 [1,3,17,12,0,9,16,15,8,0,10,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step163356 : Forces 17 181 18 [1,3,17,12,0,9,16,15,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174231⟩, True.intro⟩, True.intro⟩, step174232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163357 : Forces 17 181 18 [1,3,0,12,17,9,16,15,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step163358 : Forces 17 181 18 [1,3,0,12,0,9,16,15,8,17,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step163359 : Forces 17 181 18 [1,3,0,12,0,9,16,15,8,0,10,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step139802 : Forces 17 181 17 [1,3,0,12,0,9,16,15,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163356⟩, True.intro⟩, step163357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163358⟩, True.intro⟩, True.intro⟩, step163359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139803 : Forces 17 181 17 [1,3,0,12,0,9,0,15,8,16,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step139804 : Forces 17 181 17 [1,3,0,12,0,9,0,15,8,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step110743 : Forces 17 181 16 [1,3,0,12,0,9,0,15,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139800⟩, True.intro⟩, step139801⟩, True.intro⟩, step139802⟩, True.intro⟩, True.intro⟩, step139803⟩, True.intro⟩, True.intro⟩, step139804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139805 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139806 : Forces 17 181 17 [1,3,16,12,0,9,0,0,8,15,10,14,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x426b584d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step139807 : Forces 17 181 17 [1,3,0,12,16,9,0,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139808 : Forces 17 181 17 [1,3,0,12,0,9,16,0,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step139809 : Forces 17 181 17 [1,3,0,12,0,9,0,16,8,15,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step139810 : Forces 17 181 17 [1,3,0,12,0,9,0,0,8,15,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x65728e626394834618830c2),(4,p 0x5d728e622394834618830c2),(12,p 0x5d524e622394834518828c2),(8,p 0x55320e61e294824418820c2),(4,p 0x11447398314a1c318818c2),(2,p 0x44739c294a1c318818c2)] ?_
  decide +kernel

theorem step110744 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139806⟩, True.intro⟩, step139807⟩, True.intro⟩, step139808⟩, step139809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110745 : Forces 17 181 16 [1,3,0,12,0,9,0,0,8,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step89024 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110740⟩, True.intro⟩, step110741⟩, True.intro⟩, step110742⟩, step110743⟩, True.intro⟩, step110744⟩, True.intro⟩, True.intro⟩, step110745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89025 : Forces 17 181 15 [1,3,0,12,0,9,0,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1d318b2e5a9255320e61a314824418820c2),(333,p 0xa52839ce)] ?_
  decide +kernel

theorem step71506 : Forces 17 181 14 [1,3,0,12,0,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89019⟩, True.intro⟩, step89020⟩, True.intro⟩, step89021⟩, step89022⟩, True.intro⟩, step89023⟩, True.intro⟩, step89024⟩, step89025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53038 : Forces 17 181 13 [1,3,0,12,0,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71506
  decide +kernel

theorem step53039 : Forces 17 181 13 [1,3,0,0,12,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

end Pure17L181
