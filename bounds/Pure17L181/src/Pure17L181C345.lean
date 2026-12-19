import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20092 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20093 : Forces 17 181 12 [1,3,11,0,0,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step39205 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step39206 : Forces 17 181 13 [1,3,12,11,0,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39207 : Forces 17 181 13 [1,3,0,11,12,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x430a0c5a1354932b96730a39441c83c718838c2),(14006,p 0x430a0c59b314932b94730939439c834618830c2),(16807,p 0x430a0c59b314932a94730839439c834618830c2),(8403,p 0x430a0c59b31492ea94730839439c834618830c2),(11205,p 0x4309ec59b31492ea94730839439c834618830c2),(2801,p 0x217cc62cc96a4954c939839ca24418820c2),(1400,p 0x2174c62cc96a4954c839839ca24418820c2),(30813,p 0x216cc62cc96a4954c839839ca24418820c2),(4201,p 0xfb663165ca5249a241cc24318818c2),(4202,p 0x36631854a52489e39cc1c318818c2),(9804,p 0xd98c60a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step78181 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78182 : Forces 17 181 15 [1,3,14,11,0,6,12,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step78183 : Forces 17 181 15 [1,3,0,11,14,6,12,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2185062d09aa4992d0716830a41442083c718838c2),(14006,p 0x10c283166cc524c96838a4184a0a34618830c2),(16807,p 0x10c283166cc524c94838a418420a34618830c2),(8403,p 0x10c283166cc524b94838a418420a34618830c2),(11205,p 0x10c27b166cc524b94838a418420a34618830c2),(2801,p 0x85f318b325a9254941c4a0c24418820c2),(1400,p 0x85d318b325a9254941c420c24418820c2),(30813,p 0x85b318b325a9254941c420c24418820c2),(4201,p 0x7db318b2e52924c841c420c24318818c2),(4202,p 0x36631854a52442101c318818c2),(9804,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step78184 : Forces 17 181 15 [1,3,0,11,0,6,12,14,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x2185062cd98a48c5205a8e294626394834618830c2),(256,p 0x85b318b325a9229481e314824418820c2),(128,p 0x85b318b325a9229481e294824418820c2),(257,p 0x42d98c5972d491e294824418820c2),(513,p 0x6318)] ?_
  decide +kernel

theorem step78185 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,14,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(303,p 0x2185062c83143989325a0e2d062641483c718838c2),(758,p 0x10b66316318a2a4a0e21061e314824418820c2),(151,p 0x10b66316318a26420e21061e314824418820c2),(606,p 0x6318)] ?_
  decide +kernel

theorem step123040 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,0,10,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123041 : Forces 17 181 17 [1,3,16,11,0,6,12,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x109ad6192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step123042 : Forces 17 181 17 [1,3,0,11,16,6,12,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123043 : Forces 17 181 17 [1,3,0,11,0,6,12,16,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(483,p 0x42735835ab325a9229481e314824418820c2),(484,p 0x2135ac325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step151851 : Forces 17 181 18 [1,3,0,11,0,6,12,0,9,16,10,14,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151852 : Forces 17 181 18 [1,3,17,11,0,6,12,0,9,16,10,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac264a0e21061e3148)] ?_
  decide +kernel

theorem step151853 : Forces 17 181 18 [1,3,0,11,17,6,12,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step151854 : Forces 17 181 18 [1,3,0,11,0,6,12,17,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step151855 : Forces 17 181 18 [1,3,0,11,0,6,12,0,9,16,10,14,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step123044 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step151851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151852⟩, True.intro⟩, step151853⟩, True.intro⟩, True.intro⟩, step151854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123045 : Forces 17 181 17 [1,3,0,11,0,6,12,0,9,0,10,14,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step97939 : Forces 17 181 16 [1,3,0,11,0,6,12,0,9,0,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step123040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123041⟩, True.intro⟩, step123042⟩, True.intro⟩, True.intro⟩, step123043⟩, True.intro⟩, step123044⟩, True.intro⟩, True.intro⟩, step123045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78186 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,10,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97939
  decide +kernel

theorem step78187 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,0,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290622394834618830c2),(333,p 0xd98c5992d492a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step61766 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step78181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78182⟩, True.intro⟩, step78183⟩, True.intro⟩, True.intro⟩, step78184⟩, True.intro⟩, step78185⟩, True.intro⟩, step78186⟩, step78187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39208 : Forces 17 181 13 [1,3,0,11,0,6,12,0,9,0,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61766
  decide +kernel

theorem step39209 : Forces 17 181 13 [1,3,0,11,0,6,0,12,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 9998 [(123,p 0x430a0c59b314918a41728e626394834618830c2),(433,p 0x430a0c59b314918a41728e622394834618830c2),(61,p 0x430a0c59b314916a41728e622394834618830c2),(185,p 0x42d98c5992d4914a41324e61e314824418820c2),(186,p 0x216cc62cb96a49320e61a314824418820c2),(61,p 0x1d64c62cb94a49120e61a294824418820c2)] ?_
  decide +kernel

theorem step39210 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(95,p 0x430a0c59062873126572ce62641483c718838c2),(381,p 0x430a0c58d628631265728e622394834618830c2),(191,p 0x216cc62c631455320e61e314824418820c2),(476,p 0x216cc62c631455120e61e314824418820c2),(190,p 0xc63039ce)] ?_
  decide +kernel

theorem step78188 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step78189 : Forces 17 181 15 [1,3,14,11,0,6,0,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac1ed59931492ea92730f1ca40c51862883142),(476,p 0x2141ac1cd59931492e992730f18a40c51852882942),(1905,p 0x294a2239ce)] ?_
  decide +kernel

theorem step78190 : Forces 17 181 15 [1,3,0,11,14,6,0,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x2141ac20d59b314932b94730939439c834618830c2),(494,p 0x2141ac20d59b31492eb94730839439c834618830c2),(247,p 0x6b5a5ca5248a239cc1c318818c2),(123,p 0x6b5a294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step123046 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,0,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123047 : Forces 17 181 17 [1,3,16,11,0,6,14,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step123048 : Forces 17 181 17 [1,3,0,11,16,6,14,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step151856 : Forces 17 181 18 [1,3,0,11,0,6,14,16,9,0,10,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step151857 : Forces 17 181 18 [1,3,17,11,0,6,14,16,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step151858 : Forces 17 181 18 [1,3,0,11,17,6,14,16,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x84e6b06b5664b524529024418820c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step151859 : Forces 17 181 18 [1,3,0,11,0,6,14,16,9,17,10,12,0,8,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step151860 : Forces 17 181 18 [1,3,0,11,0,6,14,16,9,0,10,12,17,8,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step123049 : Forces 17 181 17 [1,3,0,11,0,6,14,16,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step151856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151857⟩, True.intro⟩, step151858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151859⟩, True.intro⟩, True.intro⟩, step151860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151861 : Forces 17 181 18 [1,3,0,11,0,6,14,0,9,16,10,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step151862 : Forces 17 181 18 [1,3,17,11,0,6,14,0,9,16,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step151863 : Forces 17 181 18 [1,3,0,11,17,6,14,0,9,16,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(185,p 0x8506b0835639aa1ad4992d0716830a4144a083c718838c2),(556,p 0x2141ac20d58d6a8b94838a4184a0a3c618830c2)] ?_
  decide +kernel

theorem step151864 : Forces 17 181 18 [1,3,0,11,0,6,14,17,9,16,10,12,0,8,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step151865 : Forces 17 181 18 [1,3,0,11,0,6,14,0,9,16,10,12,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step123050 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,16,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step151861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151862⟩, True.intro⟩, step151863⟩, True.intro⟩, True.intro⟩, step151864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123051 : Forces 17 181 17 [1,3,0,11,0,6,14,0,9,0,10,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97940 : Forces 17 181 16 [1,3,0,11,0,6,14,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step123046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123047⟩, True.intro⟩, step123048⟩, True.intro⟩, True.intro⟩, step123049⟩, True.intro⟩, step123050⟩, True.intro⟩, True.intro⟩, step123051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78191 : Forces 17 181 15 [1,3,0,11,0,6,14,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97940
  decide +kernel

theorem step78192 : Forces 17 181 15 [1,3,0,11,0,6,0,14,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a41528e622394834618830c2),(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step78193 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,14,10,12,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106ac6b5465728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step78194 : Forces 17 181 15 [1,3,0,11,0,6,0,0,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step61767 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step78188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78189⟩, True.intro⟩, step78190⟩, True.intro⟩, step78191⟩, step78192⟩, True.intro⟩, step78193⟩, True.intro⟩, True.intro⟩, step78194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39211 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61767
  decide +kernel

theorem step39212 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,10,0,12,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662925d728e622394834618830c2),(333,p 0x1b318b325a9255320e61e294824418820c2)] ?_
  decide +kernel

theorem step20094 : Forces 17 181 12 [1,3,0,11,0,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step39205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39206⟩, True.intro⟩, step39207⟩, True.intro⟩, step39208⟩, step39209⟩, True.intro⟩, step39210⟩, True.intro⟩, step39211⟩, step39212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20095 : Forces 17 181 12 [1,3,0,0,11,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x861418b3662925d728e612728f34618830c2),(370,p 0xd98c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step39213 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step39214 : Forces 17 181 13 [1,3,12,0,0,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step78195 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step78196 : Forces 17 181 15 [1,3,14,12,0,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step78197 : Forces 17 181 15 [1,3,0,12,14,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(131,p 0x10c283166cc524c96838a4184a0a34618830c2),(523,p 0x10c283166cc524b96838a418420a34618830c2),(261,p 0x85b318b325a9254941c420c24418820c2),(131,p 0x36c98c597294922420e1c318818c2),(65,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step78198 : Forces 17 181 15 [1,3,0,12,0,6,11,14,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x2185062cd98a48c5205a8e294626394834618830c2),(256,p 0x85b318b325a9229481e314824418820c2),(128,p 0x85b318b325a9229481e294824418820c2),(257,p 0x42d98c5972d491e294824418820c2),(513,p 0x6318)] ?_
  decide +kernel

theorem step78199 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,14,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(303,p 0x2185062c83143989325a0e2d062641483c718838c2),(758,p 0x10b66316318a2a4a0e21061e314824418820c2),(151,p 0x10b66316318a26420e21061e314824418820c2),(606,p 0x6318)] ?_
  decide +kernel

theorem step123052 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,0,10,14,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123053 : Forces 17 181 17 [1,3,16,12,0,6,11,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x109ad6192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step123054 : Forces 17 181 17 [1,3,0,12,16,6,11,0,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123055 : Forces 17 181 17 [1,3,0,12,0,6,11,16,9,0,10,14,0,8,5,2] [] Required := by
  refine priced 5003 [(213,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(319,p 0x42735835ab325a9229481e314824418820c2),(319,p 0x18c6)] ?_
  decide +kernel

theorem step170869 : Forces 17 181 19 [1,3,0,12,0,6,11,0,9,16,10,14,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step176778 : Forces 17 181 20 [1,3,18,12,0,6,11,0,9,16,10,14,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step176779 : Forces 17 181 20 [1,3,18,12,19,6,11,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step176780 : Forces 17 181 20 [1,3,18,12,0,6,11,19,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 30 ?_
  decide +kernel

theorem step176781 : Forces 17 181 20 [1,3,18,12,0,6,11,0,9,16,10,14,19,8,5,2] [] Required := by
  refine collision 0 4 12 16 34 ?_
  decide +kernel

theorem step170870 : Forces 17 181 19 [1,3,18,12,0,6,11,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step176778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176779⟩, True.intro⟩, True.intro⟩, step176780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170871 : Forces 17 181 19 [1,3,0,12,18,6,11,0,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step170872 : Forces 17 181 19 [1,3,0,12,0,6,11,18,9,16,10,14,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step170873 : Forces 17 181 19 [1,3,0,12,0,6,11,0,9,16,10,14,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step151866 : Forces 17 181 18 [1,3,0,12,0,6,11,0,9,16,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step170869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170870⟩, True.intro⟩, step170871⟩, True.intro⟩, True.intro⟩, step170872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123056 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,16,10,14,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step151866
  decide +kernel

theorem step123057 : Forces 17 181 17 [1,3,0,12,0,6,11,0,9,0,10,14,16,8,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step97941 : Forces 17 181 16 [1,3,0,12,0,6,11,0,9,0,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step123052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123053⟩, True.intro⟩, step123054⟩, True.intro⟩, True.intro⟩, step123055⟩, True.intro⟩, step123056⟩, True.intro⟩, True.intro⟩, step123057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78200 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,10,14,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97941
  decide +kernel

theorem step78201 : Forces 17 181 15 [1,3,0,12,0,6,11,0,9,0,10,0,14,8,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10a0c59d35492e5a0e2d062641483c618830c2),(322,p 0x109ac5992d492a4a0e21061e314824418820c2),(161,p 0xf9ac5992d49264a0e21061e314824418820c2),(484,p 0xd98c5972d49264a0e21061e314824418820c2),(484,p 0x5294)] ?_
  decide +kernel

theorem step61768 : Forces 17 181 14 [1,3,0,12,0,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step78195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78196⟩, True.intro⟩, step78197⟩, True.intro⟩, True.intro⟩, step78198⟩, True.intro⟩, step78199⟩, True.intro⟩, step78200⟩, step78201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39215 : Forces 17 181 13 [1,3,0,12,0,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61768
  decide +kernel

theorem step39216 : Forces 17 181 13 [1,3,0,0,12,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 9998 [(110,p 0x430a0c5a13949325a0e2d061682933c718838c2),(110,p 0x430a0c59f35492e5a0e2d061482913c718838c2),(439,p 0x430a0c59b31492e5a0e290612828f34618830c2),(440,p 0x366318294a1084091c318818c2),(110,p 0x1ad68a52818c6)] ?_
  decide +kernel

theorem step39217 : Forces 17 181 13 [1,3,0,0,0,6,11,12,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(317,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(318,p 0x430a0c59b314916a40b51c528c44f34618830c2),(317,p 0x10b6631664b52452903cb24418820c2),(159,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step39218 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,12,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c590628731264b41c5a0c5513c718838c2),(416,p 0x216cc62c631454941c420c3cb24418820c2),(417,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step78202 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step78203 : Forces 17 181 15 [1,3,14,0,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step123058 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,0,10,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123059 : Forces 17 181 17 [1,3,16,14,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step123060 : Forces 17 181 17 [1,3,0,14,16,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step123061 : Forces 17 181 17 [1,3,0,14,0,6,11,16,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 5003 [(213,p 0x10a0d6106acd98a48c5205a8e29462641483c618830c2),(319,p 0x42735835ab325a9229481e314824418820c2),(319,p 0x18c6)] ?_
  decide +kernel

theorem step123062 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,16,10,12,0,8,5,2] [] Required := by
  refine priced 10008 [(556,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(555,p 0x842018c6),(1111,p 0x18c6)] ?_
  decide +kernel

theorem step123063 : Forces 17 181 17 [1,3,0,14,0,6,11,0,9,0,10,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97942 : Forces 17 181 16 [1,3,0,14,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step123058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123059⟩, True.intro⟩, step123060⟩, True.intro⟩, True.intro⟩, step123061⟩, True.intro⟩, step123062⟩, True.intro⟩, True.intro⟩, step123063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78204 : Forces 17 181 15 [1,3,0,14,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97942
  decide +kernel

theorem step78205 : Forces 17 181 15 [1,3,0,0,14,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(371,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(370,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step78206 : Forces 17 181 15 [1,3,0,0,0,6,11,14,9,0,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(596,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(54,p 0x8506b07b5664b52452903cd24418820c2),(271,p 0x426b5864b52452903cb24418820c2),(299,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step78207 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,14,10,12,0,8,5,2] [] Required := by
  refine priced 9999 [(267,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(266,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(934,p 0xd6b442102c91c318818c2),(1066,p 0x2108)] ?_
  decide +kernel

theorem step78208 : Forces 17 181 15 [1,3,0,0,0,6,11,0,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step61769 : Forces 17 181 14 [1,3,0,0,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step78202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78203⟩, step78204⟩, step78205⟩, True.intro⟩, True.intro⟩, step78206⟩, True.intro⟩, step78207⟩, True.intro⟩, True.intro⟩, step78208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39219 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61769
  decide +kernel

theorem step39220 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,0,10,0,12,8,5,2] [] Required := by
  refine priced 99 [(6,p 0x21418b3662925cb41c520c44f34618830c2),(2,p 0x1d358b325a9254941c4a0c3cd24418820c2),(1,p 0x1b318b2e5a924c941c4a0c3cd24418820c2),(1,p 0xc98c5972d4926420e3491c318818c2),(2,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step20096 : Forces 17 181 12 [1,3,0,0,0,6,11,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step39213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39214⟩, step39215⟩, step39216⟩, True.intro⟩, True.intro⟩, step39217⟩, True.intro⟩, step39218⟩, True.intro⟩, step39219⟩, step39220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20097 : Forces 17 181 12 [1,3,0,0,0,6,0,11,9,0,10,0,0,8,5,2] [] Required := by
  refine priced 10005 [(620,p 0x861418b36629231482e51cc4cf34618830c2),(31,p 0x85b318b325a9229482649cc3cd24418820c2),(64,p 0x85b318b325a9229482641cc3cb24418820c2),(32,p 0x85b318b2e5a9229482641cc3cb24418820c2),(47,p 0x85b318b2e5a9229482641cc34b24418820c2),(143,p 0x85b318b2e5a9229482241cc34b24418820c2),(48,p 0x42d98c59729492241cc34924418820c2),(16,p 0xdb26316294a2239cc2c924318818c2),(103,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step20098 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,11,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(61,p 0x861418b20c50d624cae59cc4d13c718838c2),(333,p 0x861418b1cc50d624cae51cc4cf34618830c2),(30,p 0x861418b1ac50c624cae51cc4cf34618830c2),(515,p 0x42d98c58c628aa641cc3cd24418820c2),(152,p 0x42d98c58c628aa239cc3cd24418820c2),(242,p 0x1b64c62c89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step39221 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,0,10,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step39222 : Forces 17 181 13 [1,3,12,0,0,6,0,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step39223 : Forces 17 181 13 [1,3,0,12,0,6,0,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x42835841ab36629265528e622394834618830c2),(769,p 0x529444739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step39224 : Forces 17 181 13 [1,3,0,0,12,6,0,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(247,p 0x42835841ab36629265728e612728f34618830c2),(494,p 0x42835841ab3662925d728e610728f34618830c2),(247,p 0x1ad69729492288e73091c318818c2),(123,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step78209 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,0,10,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step78210 : Forces 17 181 15 [1,3,14,0,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step123064 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,0,10,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step123065 : Forces 17 181 17 [1,3,16,14,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step123066 : Forces 17 181 17 [1,3,0,14,16,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x8506b083566cc524c96838a4184a0a34618830c2),(371,p 0x8506b083566cc524b96838a418420a34618830c2),(370,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step123067 : Forces 17 181 17 [1,3,0,14,0,6,12,16,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(629,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(126,p 0x42835839ab32629229481e314824418820c2),(566,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step123068 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,16,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(423,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(53,p 0x8506b0835635aa325a0e290626394834618830c2),(212,p 0x427b5835ab2a4a0e25061e314824418820c2),(582,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step123069 : Forces 17 181 17 [1,3,0,14,0,6,12,0,9,0,10,11,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step97943 : Forces 17 181 16 [1,3,0,14,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step123064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123065⟩, True.intro⟩, step123066⟩, True.intro⟩, True.intro⟩, step123067⟩, True.intro⟩, step123068⟩, True.intro⟩, True.intro⟩, step123069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78211 : Forces 17 181 15 [1,3,0,14,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step97943
  decide +kernel

theorem step78212 : Forces 17 181 15 [1,3,0,0,14,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(371,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(370,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step78213 : Forces 17 181 15 [1,3,0,0,0,6,12,14,9,0,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(596,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(54,p 0x8506b07b5664b52452903cd24418820c2),(271,p 0x426b5864b52452903cb24418820c2),(299,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step78214 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,14,10,11,0,8,5,2] [] Required := by
  refine priced 9999 [(267,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(266,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(934,p 0xd6b442102c91c318818c2),(1066,p 0x2108)] ?_
  decide +kernel

theorem step78215 : Forces 17 181 15 [1,3,0,0,0,6,12,0,9,0,10,11,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step61770 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step78209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78210⟩, step78211⟩, step78212⟩, True.intro⟩, True.intro⟩, step78213⟩, True.intro⟩, step78214⟩, True.intro⟩, True.intro⟩, step78215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39225 : Forces 17 181 13 [1,3,0,0,0,6,12,0,9,0,10,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step61770
  decide +kernel

theorem step39226 : Forces 17 181 13 [1,3,0,0,0,6,0,12,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step39227 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,12,10,11,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step39228 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,0,10,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step20099 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step39221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39222⟩, step39223⟩, step39224⟩, True.intro⟩, step39225⟩, step39226⟩, True.intro⟩, step39227⟩, True.intro⟩, True.intro⟩, step39228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20100 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,10,0,11,8,5,2] [] Required := by
  refine priced 10003 [(240,p 0x4283166cc524bae51cc4cf34618830c2),(88,p 0x4283166cc524bae51cc44f34618830c2),(240,p 0x4283166cc524baa51cc44f34618830c2),(109,p 0x427b1664b524ba649cc3cd24418820c2),(306,p 0x36631664b524aa641cc3cb24418820c2),(43,p 0x3663165cb5249a239cc34b24318818c2),(131,p 0x63185cb52499e39cc34b1c318818c2),(44,p 0x63185ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step8330 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20093⟩, step20094⟩, step20095⟩, True.intro⟩, step20096⟩, step20097⟩, True.intro⟩, step20098⟩, True.intro⟩, step20099⟩, step20100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
