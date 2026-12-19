import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53711 : Forces 17 181 13 [1,3,0,0,0,10,0,0,9,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53712 : Forces 17 181 13 [1,3,12,0,0,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

theorem step90674 : Forces 17 181 15 [1,3,0,12,0,10,0,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step90675 : Forces 17 181 15 [1,3,14,12,0,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step90676 : Forces 17 181 15 [1,3,0,12,14,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x430a0c59931492ea92730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step114295 : Forces 17 181 16 [1,3,0,12,0,10,14,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114296 : Forces 17 181 16 [1,3,15,12,0,10,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step144953 : Forces 17 181 17 [1,3,0,12,15,10,14,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144954 : Forces 17 181 17 [1,3,16,12,15,10,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10c2831664c524b948389418420a),(967,p 0x85b318b325a9254941c420c),(323,p 0x42c98c5972d4926420e)] ?_
  decide +kernel

theorem step144955 : Forces 17 181 17 [1,3,0,12,15,10,14,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step144956 : Forces 17 181 17 [1,3,0,12,15,10,14,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144957 : Forces 17 181 17 [1,3,0,12,15,10,14,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144958 : Forces 17 181 17 [1,3,0,12,15,10,14,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114297 : Forces 17 181 16 [1,3,0,12,15,10,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144955⟩, True.intro⟩, step144956⟩, True.intro⟩, step144957⟩, step144958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114298 : Forces 17 181 16 [1,3,0,12,0,10,14,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114299 : Forces 17 181 16 [1,3,0,12,0,10,14,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step144959 : Forces 17 181 17 [1,3,0,12,0,10,14,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144960 : Forces 17 181 17 [1,3,16,12,0,10,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10a0d6106acd98a49729071283111ca40c51862883142),(1072,p 0x84d6b0b96a49321071a2948),(2142,p 0x14a508420294a)] ?_
  decide +kernel

theorem step144961 : Forces 17 181 17 [1,3,0,12,16,10,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(1,p 0x8506b0835664c524b948389418420a34618830c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step167564 : Forces 17 181 18 [1,3,0,12,0,10,14,16,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175834 : Forces 17 181 19 [1,3,17,12,0,10,14,16,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175835 : Forces 17 181 19 [1,3,17,12,18,10,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step177517 : Forces 17 181 20 [1,3,17,12,0,10,14,16,9,18,8,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177518 : Forces 17 181 20 [1,3,17,12,19,10,14,16,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step177519 : Forces 17 181 20 [1,3,17,12,0,10,14,16,9,18,8,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step175836 : Forces 17 181 19 [1,3,17,12,0,10,14,16,9,18,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175837 : Forces 17 181 19 [1,3,17,12,0,10,14,16,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step167565 : Forces 17 181 18 [1,3,17,12,0,10,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175836⟩, True.intro⟩, True.intro⟩, step175837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167566 : Forces 17 181 18 [1,3,0,12,17,10,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step167567 : Forces 17 181 18 [1,3,0,12,0,10,14,16,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step167568 : Forces 17 181 18 [1,3,0,12,0,10,14,16,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step144962 : Forces 17 181 17 [1,3,0,12,0,10,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167565⟩, True.intro⟩, step167566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167567⟩, True.intro⟩, True.intro⟩, step167568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144963 : Forces 17 181 17 [1,3,0,12,0,10,14,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144964 : Forces 17 181 17 [1,3,0,12,0,10,14,0,9,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114300 : Forces 17 181 16 [1,3,0,12,0,10,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144960⟩, True.intro⟩, step144961⟩, True.intro⟩, True.intro⟩, step144962⟩, True.intro⟩, step144963⟩, True.intro⟩, True.intro⟩, step144964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114301 : Forces 17 181 16 [1,3,0,12,0,10,14,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90677 : Forces 17 181 15 [1,3,0,12,0,10,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114296⟩, True.intro⟩, step114297⟩, True.intro⟩, True.intro⟩, step114298⟩, True.intro⟩, step114299⟩, True.intro⟩, step114300⟩, step114301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114302 : Forces 17 181 16 [1,3,0,12,0,10,0,14,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114303 : Forces 17 181 16 [1,3,15,12,0,10,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step114304 : Forces 17 181 16 [1,3,0,12,15,10,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step144965 : Forces 17 181 17 [1,3,0,12,0,10,15,14,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144966 : Forces 17 181 17 [1,3,16,12,0,10,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step144967 : Forces 17 181 17 [1,3,0,12,16,10,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step144968 : Forces 17 181 17 [1,3,0,12,0,10,15,14,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step167569 : Forces 17 181 18 [1,3,0,12,0,10,15,14,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167570 : Forces 17 181 18 [1,3,17,12,0,10,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step167571 : Forces 17 181 18 [1,3,0,12,17,10,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step167572 : Forces 17 181 18 [1,3,0,12,0,10,15,14,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step167573 : Forces 17 181 18 [1,3,0,12,0,10,15,14,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step144969 : Forces 17 181 17 [1,3,0,12,0,10,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167570⟩, True.intro⟩, step167571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167572⟩, True.intro⟩, True.intro⟩, step167573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144970 : Forces 17 181 17 [1,3,0,12,0,10,15,14,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step114305 : Forces 17 181 16 [1,3,0,12,0,10,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144966⟩, True.intro⟩, step144967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144968⟩, True.intro⟩, step144969⟩, step144970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114306 : Forces 17 181 16 [1,3,0,12,0,10,0,14,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step114307 : Forces 17 181 16 [1,3,0,12,0,10,0,14,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step114308 : Forces 17 181 16 [1,3,0,12,0,10,0,14,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(657,p 0x10a0c59b314916a41728e622394834618830c2),(50,p 0x10a0c5992d4916a41324e61e314824418820c2),(303,p 0xd98c5972d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step90678 : Forces 17 181 15 [1,3,0,12,0,10,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114303⟩, True.intro⟩, step114304⟩, True.intro⟩, step114305⟩, True.intro⟩, True.intro⟩, step114306⟩, True.intro⟩, step114307⟩, step114308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114309 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step114310 : Forces 17 181 16 [1,3,15,12,0,10,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step144971 : Forces 17 181 17 [1,3,0,12,15,10,0,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318932b94730939439c834618830c2),(4,p 0x2185062c6b1431892eb94730839439c834618830c2),(12,p 0x2184e62c6b1431892ea92730839439c834518828c2),(8,p 0x85b318b18c5154c839839ca24418820c2),(4,p 0x1b64c62c8a239cc1c318818c2),(2,p 0x1b318c2239ce1c318818c2)] ?_
  decide +kernel

theorem step144972 : Forces 17 181 17 [1,3,16,12,15,10,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step167574 : Forces 17 181 18 [1,3,0,12,15,10,16,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167575 : Forces 17 181 18 [1,3,17,12,15,10,16,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x859318b264a0e)] ?_
  decide +kernel

theorem step167576 : Forces 17 181 18 [1,3,0,12,15,10,16,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167577 : Forces 17 181 18 [1,3,0,12,15,10,16,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167578 : Forces 17 181 18 [1,3,0,12,15,10,16,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144973 : Forces 17 181 17 [1,3,0,12,15,10,16,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167577⟩, step167578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144974 : Forces 17 181 17 [1,3,0,12,15,10,0,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step144975 : Forces 17 181 17 [1,3,0,12,15,10,0,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(385,p 0x8506b0835635aa32b94730939439c834618830c2),(384,p 0x8506b0835635aa2ea92730839439c834618830c2),(769,p 0x44739c18c6)] ?_
  decide +kernel

theorem step144976 : Forces 17 181 17 [1,3,0,12,15,10,0,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114311 : Forces 17 181 16 [1,3,0,12,15,10,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144973⟩, step144974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144975⟩, step144976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144977 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144978 : Forces 17 181 17 [1,3,16,12,0,10,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step167579 : Forces 17 181 18 [1,3,0,12,16,10,15,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167580 : Forces 17 181 18 [1,3,17,12,16,10,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x859318b264a0e)] ?_
  decide +kernel

theorem step167581 : Forces 17 181 18 [1,3,0,12,16,10,15,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167582 : Forces 17 181 18 [1,3,0,12,16,10,15,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167583 : Forces 17 181 18 [1,3,0,12,16,10,15,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144979 : Forces 17 181 17 [1,3,0,12,16,10,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167582⟩, step167583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144980 : Forces 17 181 17 [1,3,0,12,0,10,15,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step167584 : Forces 17 181 18 [1,3,0,12,0,10,15,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167585 : Forces 17 181 18 [1,3,17,12,0,10,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x109ad61325071a3148),(1428,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step175838 : Forces 17 181 19 [1,3,0,12,17,10,15,0,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175839 : Forces 17 181 19 [1,3,18,12,17,10,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175840 : Forces 17 181 19 [1,3,0,12,17,10,15,18,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175841 : Forces 17 181 19 [1,3,0,12,17,10,15,0,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167586 : Forces 17 181 18 [1,3,0,12,17,10,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175842 : Forces 17 181 19 [1,3,0,12,0,10,15,17,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175843 : Forces 17 181 19 [1,3,18,12,0,10,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175844 : Forces 17 181 19 [1,3,0,12,18,10,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step175845 : Forces 17 181 19 [1,3,0,12,0,10,15,17,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167587 : Forces 17 181 18 [1,3,0,12,0,10,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175843⟩, True.intro⟩, step175844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167588 : Forces 17 181 18 [1,3,0,12,0,10,15,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144981 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167585⟩, True.intro⟩, step167586⟩, True.intro⟩, True.intro⟩, step167587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144982 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114312 : Forces 17 181 16 [1,3,0,12,0,10,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144978⟩, True.intro⟩, step144979⟩, True.intro⟩, True.intro⟩, step144980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144981⟩, step144982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144983 : Forces 17 181 17 [1,3,0,12,0,10,0,15,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c41728e626394834618830c2),(4,p 0x10c28316358a18c49728e622394834618830c2),(12,p 0x10c27316358a18c49524e622394834518828c2),(8,p 0x85b318b18c51320e61e294824418820c2),(4,p 0xdb26316447398314a1c318818c2),(2,p 0xd98c60739c294a1c318818c2)] ?_
  decide +kernel

theorem step144984 : Forces 17 181 17 [1,3,16,12,0,10,0,15,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step144985 : Forces 17 181 17 [1,3,0,12,16,10,0,15,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step144986 : Forces 17 181 17 [1,3,0,12,0,10,16,15,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step144987 : Forces 17 181 17 [1,3,0,12,0,10,0,15,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step144988 : Forces 17 181 17 [1,3,0,12,0,10,0,15,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114313 : Forces 17 181 16 [1,3,0,12,0,10,0,15,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144984⟩, True.intro⟩, step144985⟩, True.intro⟩, step144986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144987⟩, step144988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114314 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,14,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114315 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,14,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58e62863125d728e622394834618830c2),(476,p 0x74c62c63145d320e61e314824418820c2),(477,p 0x3263164cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90679 : Forces 17 181 15 [1,3,0,12,0,10,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114310⟩, True.intro⟩, step114311⟩, True.intro⟩, step114312⟩, step114313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114314⟩, step114315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114316 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step114317 : Forces 17 181 16 [1,3,15,12,0,10,0,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step114318 : Forces 17 181 16 [1,3,0,12,15,10,0,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac20d59b314932b94730939439c834618830c2),(416,p 0x2141ac1ed59931492ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step144989 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144990 : Forces 17 181 17 [1,3,16,12,0,10,15,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10a0d6106acd98a49729071283111ca40c51862883142),(1072,p 0x84d6b0b96a49321071a2948),(2142,p 0x14a508420294a)] ?_
  decide +kernel

theorem step144991 : Forces 17 181 17 [1,3,0,12,16,10,15,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b083566cc524c96838a4184a0a34618830c2),(1,p 0x8506b0835664c524b948389418420a34618830c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step144992 : Forces 17 181 17 [1,3,0,12,0,10,15,16,9,0,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step144993 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144994 : Forces 17 181 17 [1,3,0,12,0,10,15,0,9,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step114319 : Forces 17 181 16 [1,3,0,12,0,10,15,0,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144990⟩, True.intro⟩, step144991⟩, True.intro⟩, True.intro⟩, step144992⟩, True.intro⟩, step144993⟩, True.intro⟩, True.intro⟩, step144994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114320 : Forces 17 181 16 [1,3,0,12,0,10,0,15,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 125 [(7,p 0x2141ac20d59b314918a41728e622394834618830c2),(2,p 0x2141ac20d599314916a41524e622394834618830c2),(1,p 0x2141ac1cd599314916a41324e61e31482c518828c2),(8,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step114321 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,15,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106ac6b5465724e622394834618830c2),(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step114322 : Forces 17 181 16 [1,3,0,12,0,10,0,0,9,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step90680 : Forces 17 181 15 [1,3,0,12,0,10,0,0,9,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step114316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114317⟩, True.intro⟩, step114318⟩, True.intro⟩, step114319⟩, step114320⟩, True.intro⟩, step114321⟩, True.intro⟩, True.intro⟩, step114322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90681 : Forces 17 181 15 [1,3,0,12,0,10,0,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(256,p 0x21418b3662925d524e622394834618830c2),(257,p 0x21418b3262925d524e622394834618830c2),(256,p 0x21418b3262925d524e61e39482c518828c2),(257,p 0x19318b2e5a924d11ce61a314824418820c2),(1795,p 0x294a2239ce)] ?_
  decide +kernel

theorem step71713 : Forces 17 181 14 [1,3,0,12,0,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90675⟩, True.intro⟩, step90676⟩, True.intro⟩, step90677⟩, step90678⟩, True.intro⟩, step90679⟩, True.intro⟩, step90680⟩, step90681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53713 : Forces 17 181 13 [1,3,0,12,0,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71713
  decide +kernel

theorem step53714 : Forces 17 181 13 [1,3,0,0,12,10,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

theorem step90682 : Forces 17 181 15 [1,3,0,0,0,10,12,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90683 : Forces 17 181 15 [1,3,14,0,0,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step114323 : Forces 17 181 16 [1,3,0,14,0,10,12,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114324 : Forces 17 181 16 [1,3,15,14,0,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step144995 : Forces 17 181 17 [1,3,0,14,15,10,12,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144996 : Forces 17 181 17 [1,3,16,14,15,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step144997 : Forces 17 181 17 [1,3,0,14,15,10,12,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step144998 : Forces 17 181 17 [1,3,0,14,15,10,12,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step167589 : Forces 17 181 18 [1,3,0,14,15,10,12,0,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167590 : Forces 17 181 18 [1,3,17,14,15,10,12,0,9,0,8,16,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b9683894184a0a)] ?_
  decide +kernel

theorem step167591 : Forces 17 181 18 [1,3,0,14,15,10,12,17,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step167592 : Forces 17 181 18 [1,3,0,14,15,10,12,0,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step167593 : Forces 17 181 18 [1,3,0,14,15,10,12,0,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 11 14 39 ?_
  decide +kernel

theorem step144999 : Forces 17 181 17 [1,3,0,14,15,10,12,0,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167591⟩, True.intro⟩, step167592⟩, True.intro⟩, True.intro⟩, step167593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145000 : Forces 17 181 17 [1,3,0,14,15,10,12,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114325 : Forces 17 181 16 [1,3,0,14,15,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144997⟩, True.intro⟩, step144998⟩, True.intro⟩, step144999⟩, step145000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145001 : Forces 17 181 17 [1,3,0,14,0,10,12,15,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145002 : Forces 17 181 17 [1,3,16,14,0,10,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step145003 : Forces 17 181 17 [1,3,0,14,16,10,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0c59b314918a40b51c528c3c618830c2),(357,p 0x430a0c59b314916a40b51c528c34618830c2),(179,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step145004 : Forces 17 181 17 [1,3,0,14,0,10,12,15,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step145005 : Forces 17 181 17 [1,3,0,14,0,10,12,15,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step145006 : Forces 17 181 17 [1,3,0,14,0,10,12,15,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114326 : Forces 17 181 16 [1,3,0,14,0,10,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145002⟩, True.intro⟩, step145003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145004⟩, True.intro⟩, step145005⟩, step145006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145007 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step145008 : Forces 17 181 17 [1,3,16,14,0,10,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step167594 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167595 : Forces 17 181 18 [1,3,17,14,16,10,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x216cc62c631454941c420c),(1,p 0x859318b26420e)] ?_
  decide +kernel

theorem step167596 : Forces 17 181 18 [1,3,0,14,16,10,12,17,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167597 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step167598 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145009 : Forces 17 181 17 [1,3,0,14,16,10,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167597⟩, step167598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167599 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step167600 : Forces 17 181 18 [1,3,17,14,0,10,12,16,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x10b66316318a1e2948),(1666,p 0x1b64c62c314a)] ?_
  decide +kernel

theorem step167601 : Forces 17 181 18 [1,3,0,14,17,10,12,16,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step167602 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167603 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step145010 : Forces 17 181 17 [1,3,0,14,0,10,12,16,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167600⟩, True.intro⟩, step167601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167602⟩, step167603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145011 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145012 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,15,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114327 : Forces 17 181 16 [1,3,0,14,0,10,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145008⟩, True.intro⟩, step145009⟩, True.intro⟩, True.intro⟩, step145010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145011⟩, step145012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145013 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step145014 : Forces 17 181 17 [1,3,16,14,0,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step167604 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167605 : Forces 17 181 18 [1,3,17,14,16,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a),(1667,p 0xa5284210)] ?_
  decide +kernel

theorem step167606 : Forces 17 181 18 [1,3,0,14,16,10,12,17,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167607 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step167608 : Forces 17 181 18 [1,3,0,14,16,10,12,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145015 : Forces 17 181 17 [1,3,0,14,16,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167606⟩, True.intro⟩, step167607⟩, True.intro⟩, True.intro⟩, step167608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167609 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175846 : Forces 17 181 19 [1,3,17,14,0,10,12,16,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175847 : Forces 17 181 19 [1,3,17,14,18,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 28 ?_
  decide +kernel

theorem step175848 : Forces 17 181 19 [1,3,17,14,0,10,12,16,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step175849 : Forces 17 181 19 [1,3,17,14,0,10,12,16,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step167610 : Forces 17 181 18 [1,3,17,14,0,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175848⟩, True.intro⟩, True.intro⟩, step175849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175850 : Forces 17 181 19 [1,3,0,14,17,10,12,16,9,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175851 : Forces 17 181 19 [1,3,18,14,17,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175852 : Forces 17 181 19 [1,3,0,14,17,10,12,16,9,18,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step175853 : Forces 17 181 19 [1,3,0,14,17,10,12,16,9,0,8,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167611 : Forces 17 181 18 [1,3,0,14,17,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175852⟩, True.intro⟩, True.intro⟩, step175853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167612 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167613 : Forces 17 181 18 [1,3,0,14,0,10,12,16,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step145016 : Forces 17 181 17 [1,3,0,14,0,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167610⟩, True.intro⟩, step167611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167612⟩, True.intro⟩, True.intro⟩, step167613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167614 : Forces 17 181 18 [1,3,0,14,0,10,12,0,9,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167615 : Forces 17 181 18 [1,3,17,14,0,10,12,0,9,16,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step167616 : Forces 17 181 18 [1,3,0,14,17,10,12,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step167617 : Forces 17 181 18 [1,3,0,14,0,10,12,17,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step167618 : Forces 17 181 18 [1,3,0,14,0,10,12,0,9,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145017 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167615⟩, True.intro⟩, step167616⟩, True.intro⟩, True.intro⟩, step167617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145018 : Forces 17 181 17 [1,3,0,14,0,10,12,0,9,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114328 : Forces 17 181 16 [1,3,0,14,0,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145014⟩, True.intro⟩, step145015⟩, True.intro⟩, True.intro⟩, step145016⟩, True.intro⟩, step145017⟩, True.intro⟩, True.intro⟩, step145018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114329 : Forces 17 181 16 [1,3,0,14,0,10,12,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90684 : Forces 17 181 15 [1,3,0,14,0,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114324⟩, True.intro⟩, step114325⟩, True.intro⟩, True.intro⟩, step114326⟩, True.intro⟩, step114327⟩, True.intro⟩, step114328⟩, step114329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114330 : Forces 17 181 16 [1,3,0,0,14,10,12,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step114331 : Forces 17 181 16 [1,3,15,0,14,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step145019 : Forces 17 181 17 [1,3,0,15,14,10,12,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step145020 : Forces 17 181 17 [1,3,16,15,14,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10c2831664c524b948389418420a),(138,p 0x859318b2e5a924c941c420c),(695,p 0x42c98c5972d4926420e),(1667,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step145021 : Forces 17 181 17 [1,3,0,15,14,10,12,16,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0c59b314918a40b51c528c3c618830c2),(357,p 0x430a0c59b314916a40b51c528c34618830c2),(179,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step145022 : Forces 17 181 17 [1,3,0,15,14,10,12,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step145023 : Forces 17 181 17 [1,3,0,15,14,10,12,0,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145024 : Forces 17 181 17 [1,3,0,15,14,10,12,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114332 : Forces 17 181 16 [1,3,0,15,14,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145021⟩, True.intro⟩, step145022⟩, True.intro⟩, step145023⟩, step145024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114333 : Forces 17 181 16 [1,3,0,0,14,10,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step114334 : Forces 17 181 16 [1,3,0,0,14,10,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step145025 : Forces 17 181 17 [1,3,0,0,14,10,12,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step145026 : Forces 17 181 17 [1,3,16,0,14,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step167619 : Forces 17 181 18 [1,3,0,16,14,10,12,0,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167620 : Forces 17 181 18 [1,3,17,16,14,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167621 : Forces 17 181 18 [1,3,0,16,14,10,12,17,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167622 : Forces 17 181 18 [1,3,0,16,14,10,12,0,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step167623 : Forces 17 181 18 [1,3,0,16,14,10,12,0,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145027 : Forces 17 181 17 [1,3,0,16,14,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167621⟩, True.intro⟩, step167622⟩, True.intro⟩, True.intro⟩, step167623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145028 : Forces 17 181 17 [1,3,0,0,14,10,12,16,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc52462902d4714a30f34618830c2),(370,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step145029 : Forces 17 181 17 [1,3,0,0,14,10,12,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step145030 : Forces 17 181 17 [1,3,0,0,14,10,12,0,9,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114335 : Forces 17 181 16 [1,3,0,0,14,10,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step145025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145026⟩, step145027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145028⟩, True.intro⟩, step145029⟩, True.intro⟩, True.intro⟩, step145030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114336 : Forces 17 181 16 [1,3,0,0,14,10,12,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290610828f34618830c2),(666,p 0x3263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step90685 : Forces 17 181 15 [1,3,0,0,14,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114331⟩, step114332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114333⟩, True.intro⟩, step114334⟩, True.intro⟩, step114335⟩, step114336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114337 : Forces 17 181 16 [1,3,0,0,0,10,12,14,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step114338 : Forces 17 181 16 [1,3,15,0,0,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step145031 : Forces 17 181 17 [1,3,0,15,0,10,12,14,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step145032 : Forces 17 181 17 [1,3,16,15,0,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step145033 : Forces 17 181 17 [1,3,0,15,16,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145034 : Forces 17 181 17 [1,3,0,15,0,10,12,14,9,16,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58e6286312318826414834618830c2),(476,p 0x10b66316318a1e294824418820c2),(477,p 0x1d64c62c314a1c318818c2)] ?_
  decide +kernel

theorem step167624 : Forces 17 181 18 [1,3,0,15,0,10,12,14,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167625 : Forces 17 181 18 [1,3,17,15,0,10,12,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step167626 : Forces 17 181 18 [1,3,0,15,17,10,12,14,9,0,8,16,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167627 : Forces 17 181 18 [1,3,0,15,0,10,12,14,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step167628 : Forces 17 181 18 [1,3,0,15,0,10,12,14,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step145035 : Forces 17 181 17 [1,3,0,15,0,10,12,14,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167625⟩, True.intro⟩, step167626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167627⟩, True.intro⟩, True.intro⟩, step167628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145036 : Forces 17 181 17 [1,3,0,15,0,10,12,14,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114339 : Forces 17 181 16 [1,3,0,15,0,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145032⟩, True.intro⟩, step145033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145034⟩, True.intro⟩, step145035⟩, step145036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114340 : Forces 17 181 16 [1,3,0,0,15,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 250 [(2,p 0x10c283166cc52462902d4716a31134618830c2),(9,p 0x10c2831664c5245a902d4714a31134618830c2),(7,p 0x10c2831664c5245a902d4714a30f34518828c2),(1,p 0x2164c62cb96a48b24418820c2),(14,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step114341 : Forces 17 181 16 [1,3,0,0,0,10,12,14,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step114342 : Forces 17 181 16 [1,3,0,0,0,10,12,14,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step114343 : Forces 17 181 16 [1,3,0,0,0,10,12,14,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90686 : Forces 17 181 15 [1,3,0,0,0,10,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114338⟩, step114339⟩, step114340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114341⟩, True.intro⟩, step114342⟩, step114343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90687 : Forces 17 181 15 [1,3,0,0,0,10,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step90688 : Forces 17 181 15 [1,3,0,0,0,10,12,0,9,0,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step90689 : Forces 17 181 15 [1,3,0,0,0,10,12,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71714 : Forces 17 181 14 [1,3,0,0,0,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90683⟩, step90684⟩, step90685⟩, True.intro⟩, True.intro⟩, step90686⟩, True.intro⟩, step90687⟩, True.intro⟩, step90688⟩, step90689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53715 : Forces 17 181 13 [1,3,0,0,0,10,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71714
  decide +kernel

end Pure17L181
