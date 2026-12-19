import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12043 : Forces 17 181 11 [1,3,0,0,0,0,0,0,9,0,8,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4995d54cf34618830c2),(4,p 0x2185062cd98a4975d544f34618830c2),(12,p 0x2184e62cd98a49755344f34518828c2),(8,p 0x216cc62cc96a4954d13cb24418820c2),(4,p 0x1b64c62cb94a49144f3491c318818c2),(2,p 0x1b318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step12044 : Forces 17 181 11 [1,3,10,0,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53693 : Forces 17 181 13 [1,3,0,10,0,0,0,0,9,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caeaa6394834618830c2),(4,p 0x10c283166cc524baeaa2394834618830c2),(12,p 0x10c273166cc524baa9a2394834518828c2),(8,p 0x10b6631664b524aa689e294824418820c2),(4,p 0x36c98c59729492289e314a1c318818c2),(2,p 0x366318294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step53694 : Forces 17 181 13 [1,3,12,10,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x861418b3a6a9265755320a41051872883942),(114,p 0x861418b366a926575531ca40e51872883942),(18,p 0x861418b3662926575531ca40e51872883942),(246,p 0x861398b3662925d555118a40c51862883142),(13,p 0x861398b3662925d54d118a40c51852882942),(42,p 0x85d358b325a925d344f18a40a51852882942),(464,p 0x2174d62cc96a4954d13c52902946),(41,p 0x216cd62cc96a4954d13c52902946),(5,p 0x1d6cc62cc94a49344f3452902946),(36,p 0x1b6cc62cc94a49344f3452902946),(5,p 0x1b6cc62cb94a49344f3452902946),(39,p 0x1b64c62cb94a49344f3452902946),(4,p 0x36c98c59729492689e314a),(41,p 0x36c98c59729492689e294a),(91,p 0xdb263162d4a2289a294a),(5,p 0xdb26316294a2289a294a),(986,p 0x366318294a2279a294a),(135,p 0x18c60a52889e318c)] ?_
  decide +kernel

theorem step53695 : Forces 17 181 13 [1,3,0,10,12,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(169,p 0x861418b366292657549314398834618830c2),(339,p 0x861398b3262925d54c8314398834518828c2),(339,p 0x861398b3262925d54c731439882c518828c2),(170,p 0x85d318b325a925d344731431882c518828c2),(339,p 0x294a1e318c),(169,p 0xa528318c)] ?_
  decide +kernel

theorem step90650 : Forces 17 181 15 [1,3,0,10,0,12,0,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step90651 : Forces 17 181 15 [1,3,14,10,0,12,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step90652 : Forces 17 181 15 [1,3,0,10,14,12,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x430a0c59931492ea92730839439c834618830c2),(1667,p 0x294a2239ce)] ?_
  decide +kernel

theorem step114246 : Forces 17 181 16 [1,3,0,10,0,12,14,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114247 : Forces 17 181 16 [1,3,15,10,0,12,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step114248 : Forces 17 181 16 [1,3,0,10,15,12,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10c2831664c524b968389418420a34618830c2),(834,p 0xa5284210)] ?_
  decide +kernel

theorem step144899 : Forces 17 181 17 [1,3,0,10,0,12,14,15,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144900 : Forces 17 181 17 [1,3,16,10,0,12,14,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 6 8 29 ?_
  decide +kernel

theorem step144901 : Forces 17 181 17 [1,3,0,10,16,12,14,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step144902 : Forces 17 181 17 [1,3,0,10,0,12,14,15,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step144903 : Forces 17 181 17 [1,3,0,10,0,12,14,15,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step144904 : Forces 17 181 17 [1,3,0,10,0,12,14,15,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step114249 : Forces 17 181 16 [1,3,0,10,0,12,14,15,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144900⟩, True.intro⟩, step144901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144902⟩, True.intro⟩, step144903⟩, step144904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144905 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144906 : Forces 17 181 17 [1,3,16,10,0,12,14,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144907 : Forces 17 181 17 [1,3,0,10,16,12,14,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step167509 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step167510 : Forces 17 181 18 [1,3,17,10,0,12,14,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 6 8 30 ?_
  decide +kernel

theorem step167511 : Forces 17 181 18 [1,3,0,10,17,12,14,16,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step167512 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,15,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step167513 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,15,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step144908 : Forces 17 181 17 [1,3,0,10,0,12,14,16,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167510⟩, True.intro⟩, step167511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167512⟩, step167513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144909 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144910 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,15,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x85062c6b1431892e520e25062239482c518828c2),(1177,p 0xc98c59321071a294824318818c2)] ?_
  decide +kernel

theorem step114250 : Forces 17 181 16 [1,3,0,10,0,12,14,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144906⟩, True.intro⟩, step144907⟩, True.intro⟩, True.intro⟩, step144908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144909⟩, step144910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144911 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144912 : Forces 17 181 17 [1,3,16,10,0,12,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144913 : Forces 17 181 17 [1,3,0,10,16,12,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step167514 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167515 : Forces 17 181 18 [1,3,17,10,0,12,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 8 30 ?_
  decide +kernel

theorem step167516 : Forces 17 181 18 [1,3,0,10,17,12,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step167517 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,17,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167518 : Forces 17 181 18 [1,3,0,10,0,12,14,16,9,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step144914 : Forces 17 181 17 [1,3,0,10,0,12,14,16,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167515⟩, True.intro⟩, step167516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167517⟩, True.intro⟩, True.intro⟩, step167518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167519 : Forces 17 181 18 [1,3,0,10,0,12,14,0,9,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167520 : Forces 17 181 18 [1,3,17,10,0,12,14,0,9,16,8,15,0,6,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x109ad61325071a3148),(1428,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step167521 : Forces 17 181 18 [1,3,0,10,17,12,14,0,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step167522 : Forces 17 181 18 [1,3,0,10,0,12,14,17,9,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167523 : Forces 17 181 18 [1,3,0,10,0,12,14,0,9,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144915 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167520⟩, True.intro⟩, step167521⟩, True.intro⟩, True.intro⟩, step167522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144916 : Forces 17 181 17 [1,3,0,10,0,12,14,0,9,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114251 : Forces 17 181 16 [1,3,0,10,0,12,14,0,9,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144912⟩, True.intro⟩, step144913⟩, True.intro⟩, True.intro⟩, step144914⟩, True.intro⟩, step144915⟩, True.intro⟩, True.intro⟩, step144916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114252 : Forces 17 181 16 [1,3,0,10,0,12,14,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90653 : Forces 17 181 15 [1,3,0,10,0,12,14,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114247⟩, True.intro⟩, step114248⟩, True.intro⟩, True.intro⟩, step114249⟩, True.intro⟩, step114250⟩, True.intro⟩, step114251⟩, step114252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114253 : Forces 17 181 16 [1,3,0,10,0,12,0,14,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step114254 : Forces 17 181 16 [1,3,15,10,0,12,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step114255 : Forces 17 181 16 [1,3,0,10,15,12,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step144917 : Forces 17 181 17 [1,3,0,10,0,12,15,14,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144918 : Forces 17 181 17 [1,3,16,10,0,12,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 6 8 29 ?_
  decide +kernel

theorem step144919 : Forces 17 181 17 [1,3,0,10,16,12,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step167524 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step167525 : Forces 17 181 18 [1,3,17,10,0,12,15,14,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 27 ?_
  decide +kernel

theorem step167526 : Forces 17 181 18 [1,3,0,10,17,12,15,14,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step167527 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,16,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167528 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,16,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step144920 : Forces 17 181 17 [1,3,0,10,0,12,15,14,9,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167525⟩, True.intro⟩, step167526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167527⟩, step167528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167529 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167530 : Forces 17 181 18 [1,3,17,10,0,12,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 27 ?_
  decide +kernel

theorem step167531 : Forces 17 181 18 [1,3,0,10,17,12,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 29 ?_
  decide +kernel

theorem step167532 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,17,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step167533 : Forces 17 181 18 [1,3,0,10,0,12,15,14,9,0,8,16,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step144921 : Forces 17 181 17 [1,3,0,10,0,12,15,14,9,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167530⟩, True.intro⟩, step167531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167532⟩, True.intro⟩, True.intro⟩, step167533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144922 : Forces 17 181 17 [1,3,0,10,0,12,15,14,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step114256 : Forces 17 181 16 [1,3,0,10,0,12,15,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144918⟩, True.intro⟩, step144919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144920⟩, True.intro⟩, step144921⟩, step144922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114257 : Forces 17 181 16 [1,3,0,10,0,12,0,14,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step114258 : Forces 17 181 16 [1,3,0,10,0,12,0,14,9,0,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step114259 : Forces 17 181 16 [1,3,0,10,0,12,0,14,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(657,p 0x10a0c59b314916a41728e622394834618830c2),(50,p 0x10a0c5992d4916a41324e61e314824418820c2),(303,p 0xd98c5972d4914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step90654 : Forces 17 181 15 [1,3,0,10,0,12,0,14,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114254⟩, True.intro⟩, step114255⟩, True.intro⟩, step114256⟩, True.intro⟩, True.intro⟩, step114257⟩, True.intro⟩, step114258⟩, step114259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114260 : Forces 17 181 16 [1,3,0,10,0,12,0,0,9,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step114261 : Forces 17 181 16 [1,3,15,10,0,12,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step114262 : Forces 17 181 16 [1,3,0,10,15,12,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2185062c6b14318932b92730839439c834618830c2),(333,p 0x2164c62c9a239cc24418820c2),(1000,p 0x2239ce)] ?_
  decide +kernel

theorem step144923 : Forces 17 181 17 [1,3,0,10,0,12,15,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144924 : Forces 17 181 17 [1,3,16,10,0,12,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071a2948)] ?_
  decide +kernel

theorem step167534 : Forces 17 181 18 [1,3,0,10,16,12,15,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167535 : Forces 17 181 18 [1,3,17,10,16,12,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step167536 : Forces 17 181 18 [1,3,0,10,16,12,15,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step175822 : Forces 17 181 19 [1,3,0,10,16,12,15,0,9,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175823 : Forces 17 181 19 [1,3,18,10,16,12,15,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175824 : Forces 17 181 19 [1,3,0,10,16,12,15,18,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step175825 : Forces 17 181 19 [1,3,0,10,16,12,15,0,9,14,8,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167537 : Forces 17 181 18 [1,3,0,10,16,12,15,0,9,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167538 : Forces 17 181 18 [1,3,0,10,16,12,15,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144925 : Forces 17 181 17 [1,3,0,10,16,12,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167537⟩, step167538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144926 : Forces 17 181 17 [1,3,0,10,0,12,15,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step167539 : Forces 17 181 18 [1,3,0,10,0,12,15,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167540 : Forces 17 181 18 [1,3,17,10,0,12,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step167541 : Forces 17 181 18 [1,3,0,10,17,12,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step175826 : Forces 17 181 19 [1,3,0,10,0,12,15,17,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175827 : Forces 17 181 19 [1,3,18,10,0,12,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175828 : Forces 17 181 19 [1,3,0,10,18,12,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step175829 : Forces 17 181 19 [1,3,0,10,0,12,15,17,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167542 : Forces 17 181 18 [1,3,0,10,0,12,15,17,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175827⟩, True.intro⟩, step175828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167543 : Forces 17 181 18 [1,3,0,10,0,12,15,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144927 : Forces 17 181 17 [1,3,0,10,0,12,15,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167540⟩, True.intro⟩, step167541⟩, True.intro⟩, True.intro⟩, step167542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144928 : Forces 17 181 17 [1,3,0,10,0,12,15,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step114263 : Forces 17 181 16 [1,3,0,10,0,12,15,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144924⟩, True.intro⟩, step144925⟩, True.intro⟩, True.intro⟩, step144926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144927⟩, step144928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114264 : Forces 17 181 16 [1,3,0,10,0,12,0,15,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e622394834618830c2),(555,p 0x85b318b18c5131ce61a314824418820c2),(556,p 0x739c294a)] ?_
  decide +kernel

theorem step114265 : Forces 17 181 16 [1,3,0,10,0,12,0,0,9,14,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114266 : Forces 17 181 16 [1,3,0,10,0,12,0,0,9,14,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58e62863125d728e622394834618830c2),(476,p 0x74c62c63145d320e61e314824418820c2),(477,p 0x3263164cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90655 : Forces 17 181 15 [1,3,0,10,0,12,0,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114261⟩, True.intro⟩, step114262⟩, True.intro⟩, step114263⟩, step114264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114265⟩, step114266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90656 : Forces 17 181 15 [1,3,0,10,0,12,0,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629265724e622394834618830c2),(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step90657 : Forces 17 181 15 [1,3,0,10,0,12,0,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(256,p 0x21418b3662925d524e622394834618830c2),(257,p 0x21418b3262925d524e622394834618830c2),(256,p 0x21418b3262925d524e61e39482c518828c2),(257,p 0x19318b2e5a924d11ce61a314824418820c2),(1795,p 0x294a2239ce)] ?_
  decide +kernel

theorem step71710 : Forces 17 181 14 [1,3,0,10,0,12,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90651⟩, True.intro⟩, step90652⟩, True.intro⟩, step90653⟩, step90654⟩, True.intro⟩, step90655⟩, True.intro⟩, step90656⟩, step90657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53696 : Forces 17 181 13 [1,3,0,10,0,12,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71710
  decide +kernel

theorem step90658 : Forces 17 181 15 [1,3,0,10,0,0,12,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step90659 : Forces 17 181 15 [1,3,14,10,0,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step90660 : Forces 17 181 15 [1,3,0,10,14,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x4309cc59931492e520e4c831439882c518828c2),(714,p 0x4309cc59931492e520e4c731439882c518828c2),(238,p 0x1d64c62cb96a49321071e318a24418820c2),(477,p 0x14a508420318c)] ?_
  decide +kernel

theorem step114267 : Forces 17 181 16 [1,3,0,10,0,14,12,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step114268 : Forces 17 181 16 [1,3,15,10,0,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step144929 : Forces 17 181 17 [1,3,0,10,15,14,12,0,9,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144930 : Forces 17 181 17 [1,3,16,10,15,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144931 : Forces 17 181 17 [1,3,0,10,15,14,12,16,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step144932 : Forces 17 181 17 [1,3,0,10,15,14,12,0,9,16,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step144933 : Forces 17 181 17 [1,3,0,10,15,14,12,0,9,0,8,16,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b968389418420a34618830c2)] ?_
  decide +kernel

theorem step144934 : Forces 17 181 17 [1,3,0,10,15,14,12,0,9,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114269 : Forces 17 181 16 [1,3,0,10,15,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144931⟩, True.intro⟩, step144932⟩, True.intro⟩, step144933⟩, step144934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114270 : Forces 17 181 16 [1,3,0,10,0,14,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x10c2731664c5245a9029472239482c518828c2),(416,p 0x10c2731664c5245a9029471e39482c518828c2),(417,p 0x42c98c5972d491a294824418820c2),(833,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step144935 : Forces 17 181 17 [1,3,0,10,0,14,12,0,9,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144936 : Forces 17 181 17 [1,3,16,10,0,14,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144937 : Forces 17 181 17 [1,3,0,10,16,14,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step144938 : Forces 17 181 17 [1,3,0,10,0,14,12,16,9,15,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431891e39482c518828c2),(666,p 0x10b66316318a1e314824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step144939 : Forces 17 181 17 [1,3,0,10,0,14,12,0,9,15,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144940 : Forces 17 181 17 [1,3,0,10,0,14,12,0,9,15,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x85062c6b1431892e520e25062239482c518828c2),(1177,p 0xc98c59321071a294824318818c2)] ?_
  decide +kernel

theorem step114271 : Forces 17 181 16 [1,3,0,10,0,14,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144936⟩, True.intro⟩, step144937⟩, True.intro⟩, True.intro⟩, step144938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144939⟩, step144940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114272 : Forces 17 181 16 [1,3,0,10,0,14,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e25061e39482c518828c2),(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step114273 : Forces 17 181 16 [1,3,0,10,0,14,12,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90661 : Forces 17 181 15 [1,3,0,10,0,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114268⟩, True.intro⟩, step114269⟩, True.intro⟩, True.intro⟩, step114270⟩, True.intro⟩, step114271⟩, True.intro⟩, step114272⟩, step114273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90662 : Forces 17 181 15 [1,3,0,10,0,0,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(805,p 0x4309cc599314916a40a51c9a239482c518828c2),(287,p 0x216cc62cc96a48a52089e314824418820c2),(57,p 0x216cc62cc96a48a52089a294824418820c2),(115,p 0xeb263165ca52479a294824418820c2),(345,p 0x18c60a528318c)] ?_
  decide +kernel

theorem step90663 : Forces 17 181 15 [1,3,0,10,0,0,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(952,p 0x4309cc58c62863125ca41c99e39482c518828c2),(238,p 0xeb263164c841c79a294824418820c2),(715,p 0x21081a294a)] ?_
  decide +kernel

theorem step90664 : Forces 17 181 15 [1,3,0,10,0,0,12,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10000 [(1000,p 0x42835839ab3262925ca41c99e39482c518828c2),(333,p 0x529421081a294a1c318818c2),(667,p 0x529421081a294a)] ?_
  decide +kernel

theorem step90665 : Forces 17 181 15 [1,3,0,10,0,0,12,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(192,p 0x21418b3662925cb41c9a2394834518828c2),(193,p 0x21418b3262925cb41c9a239482c518828c2),(192,p 0x21418b3262925ca41c99e39482c518828c2),(192,p 0x1b318b2e5a924c841c79a294824418820c2),(1154,p 0x19318b2e52924c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71711 : Forces 17 181 14 [1,3,0,10,0,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90659⟩, True.intro⟩, step90660⟩, step90661⟩, True.intro⟩, step90662⟩, True.intro⟩, step90663⟩, True.intro⟩, step90664⟩, step90665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53697 : Forces 17 181 13 [1,3,0,10,0,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71711
  decide +kernel

theorem step53698 : Forces 17 181 13 [1,3,0,10,0,0,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(123,p 0x861418b36629231482eaa6414834618830c2),(165,p 0x861418b36629231482e9a2394834618830c2),(412,p 0x861398b3262922d482a9a239482c518828c2),(411,p 0x85b318b325a9229482689a314824418820c2),(41,p 0x3ac98c59729492679a294824418820c2),(124,p 0x318c14a50f34529418c6)] ?_
  decide +kernel

theorem step53699 : Forces 17 181 13 [1,3,0,10,0,0,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b1cc50c624cae9a2394834618830c2),(1,p 0x861398b18c50c624baa99e39482c518828c2),(1,p 0x42d98c58c628aa679a314824418820c2),(1,p 0x42c98c58c6289a279a294824418820c2),(1,p 0x318c2279a294a),(3,p 0x2279a294a),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step53700 : Forces 17 181 13 [1,3,0,10,0,0,0,0,9,0,8,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524baa99e39482c518828c2),(1,p 0x529444f34529418c6)] ?_
  decide +kernel

theorem step53701 : Forces 17 181 13 [1,3,0,10,0,0,0,0,9,0,8,0,12,6,5,2] [] Required := by
  refine priced 10004 [(178,p 0x4283166cc524bae9a2394834618830c2),(355,p 0x42831664c524bae9a239482c518828c2),(45,p 0x42831664c524baa9a239482c518828c2),(133,p 0x42831664c524baa99e39482c518828c2),(45,p 0x42731664b524baa99e39482c518828c2),(444,p 0x3263165cb5249a279a294824418820c2),(756,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step28845 : Forces 17 181 12 [1,3,0,10,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53694⟩, True.intro⟩, step53695⟩, step53696⟩, step53697⟩, step53698⟩, True.intro⟩, step53699⟩, True.intro⟩, step53700⟩, step53701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12045 : Forces 17 181 11 [1,3,0,10,0,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28845
  decide +kernel

theorem step53702 : Forces 17 181 13 [1,3,0,0,10,0,0,0,9,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524caea92628f34618830c2),(4,p 0x10c283166cc524baea90628f34618830c2),(12,p 0x10c273166cc524baa990628f34518828c2),(8,p 0x10b6631664b524aa688e628b24418820c2),(4,p 0xdb263165ca5248a278c62891c318818c2),(2,p 0x366318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step53703 : Forces 17 181 13 [1,3,12,0,10,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5113c63182108)] ?_
  decide +kernel

theorem step53704 : Forces 17 181 13 [1,3,0,12,10,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(323,p 0x861418b3662925d74c8314398834618830c2),(322,p 0x861398b3262925d54c8314398834518828c2),(108,p 0x861398b3262925d54c831439882c518828c2),(215,p 0x85d358b3262925d344731431882c518828c2),(645,p 0xa52889e318c),(215,p 0xa52839ce)] ?_
  decide +kernel

theorem step53705 : Forces 17 181 13 [1,3,0,0,10,12,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x861418b3662925d728e612728f34618830c2),(666,p 0x3ac98c59729492678e730b1c318818c2)] ?_
  decide +kernel

theorem step90666 : Forces 17 181 15 [1,3,0,0,10,0,12,0,9,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90667 : Forces 17 181 15 [1,3,14,0,10,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step114274 : Forces 17 181 16 [1,3,0,14,10,0,12,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step114275 : Forces 17 181 16 [1,3,15,14,10,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062d098a49931072e518a24c41061873083982),(46,p 0x2185062d098a49931072a498a20c40e61863083182),(2,p 0x2185062cf98a4992d072a498a20c40e61863083182),(78,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(321,p 0x861418b3262925ca41c99062873103186),(379,p 0x42f98c5992d492a4a0e4473143188),(81,p 0x216cc62cc96a495250722398a),(308,p 0x2164c62cb96a49521071e398a),(14,p 0x1b318c14a51121071e318a),(29,p 0x1b318c14a508420318c),(978,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step114276 : Forces 17 181 16 [1,3,0,14,10,15,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10c2831664c524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step114277 : Forces 17 181 16 [1,3,0,14,10,0,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step114278 : Forces 17 181 16 [1,3,0,14,10,0,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step114279 : Forces 17 181 16 [1,3,0,14,10,0,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831439882c518828c2),(1,p 0x294a10840631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step114280 : Forces 17 181 16 [1,3,0,14,10,0,12,0,9,0,8,0,15,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0c59931492e5a0e4c8314398834618830c2),(1,p 0x109cc5992d492e520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step90668 : Forces 17 181 15 [1,3,0,14,10,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114275⟩, True.intro⟩, True.intro⟩, step114276⟩, True.intro⟩, step114277⟩, True.intro⟩, step114278⟩, True.intro⟩, step114279⟩, step114280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114281 : Forces 17 181 16 [1,3,0,0,10,14,12,0,9,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step114282 : Forces 17 181 16 [1,3,15,0,10,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step114283 : Forces 17 181 16 [1,3,0,15,10,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10c2831664c524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step114284 : Forces 17 181 16 [1,3,0,0,10,14,12,15,9,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step114285 : Forces 17 181 16 [1,3,0,0,10,14,12,0,9,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step114286 : Forces 17 181 16 [1,3,0,0,10,14,12,0,9,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b3149325a0e250612828f34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step114287 : Forces 17 181 16 [1,3,0,0,10,14,12,0,9,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90669 : Forces 17 181 15 [1,3,0,0,10,14,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114282⟩, step114283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114284⟩, True.intro⟩, step114285⟩, True.intro⟩, step114286⟩, step114287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90670 : Forces 17 181 15 [1,3,0,0,10,0,12,14,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step114288 : Forces 17 181 16 [1,3,0,0,10,0,12,0,9,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114289 : Forces 17 181 16 [1,3,15,0,10,0,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step144941 : Forces 17 181 17 [1,3,0,15,10,0,12,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144942 : Forces 17 181 17 [1,3,16,15,10,0,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step167544 : Forces 17 181 18 [1,3,0,15,10,16,12,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167545 : Forces 17 181 18 [1,3,17,15,10,16,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x859318b26420e),(1666,p 0x759318b26420e)] ?_
  decide +kernel

theorem step167546 : Forces 17 181 18 [1,3,0,15,10,16,12,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step167547 : Forces 17 181 18 [1,3,0,15,10,16,12,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step167548 : Forces 17 181 18 [1,3,0,15,10,16,12,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step144943 : Forces 17 181 17 [1,3,0,15,10,16,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167547⟩, step167548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144944 : Forces 17 181 17 [1,3,0,15,10,0,12,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step167549 : Forces 17 181 18 [1,3,0,15,10,0,12,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step167550 : Forces 17 181 18 [1,3,17,15,10,0,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step175830 : Forces 17 181 19 [1,3,0,15,10,17,12,0,9,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175831 : Forces 17 181 19 [1,3,18,15,10,17,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175832 : Forces 17 181 19 [1,3,0,15,10,17,12,18,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 8 12 47 ?_
  decide +kernel

theorem step175833 : Forces 17 181 19 [1,3,0,15,10,17,12,0,9,14,8,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step167551 : Forces 17 181 18 [1,3,0,15,10,17,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167552 : Forces 17 181 18 [1,3,0,15,10,0,12,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step167553 : Forces 17 181 18 [1,3,0,15,10,0,12,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144945 : Forces 17 181 17 [1,3,0,15,10,0,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167550⟩, True.intro⟩, True.intro⟩, step167551⟩, True.intro⟩, step167552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144946 : Forces 17 181 17 [1,3,0,15,10,0,12,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114290 : Forces 17 181 16 [1,3,0,15,10,0,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144942⟩, True.intro⟩, True.intro⟩, step144943⟩, True.intro⟩, step144944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144945⟩, step144946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144947 : Forces 17 181 17 [1,3,0,0,10,15,12,0,9,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144948 : Forces 17 181 17 [1,3,16,0,10,15,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step167554 : Forces 17 181 18 [1,3,0,16,10,15,12,0,9,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167555 : Forces 17 181 18 [1,3,17,16,10,15,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step167556 : Forces 17 181 18 [1,3,0,16,10,15,12,17,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step167557 : Forces 17 181 18 [1,3,0,16,10,15,12,0,9,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step167558 : Forces 17 181 18 [1,3,0,16,10,15,12,0,9,14,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144949 : Forces 17 181 17 [1,3,0,16,10,15,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167557⟩, step167558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144950 : Forces 17 181 17 [1,3,0,0,10,15,12,16,9,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step167559 : Forces 17 181 18 [1,3,0,0,10,15,12,0,9,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167560 : Forces 17 181 18 [1,3,17,0,10,15,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step167561 : Forces 17 181 18 [1,3,0,17,10,15,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step167562 : Forces 17 181 18 [1,3,0,0,10,15,12,17,9,14,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step167563 : Forces 17 181 18 [1,3,0,0,10,15,12,0,9,14,8,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step144951 : Forces 17 181 17 [1,3,0,0,10,15,12,0,9,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167560⟩, step167561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144952 : Forces 17 181 17 [1,3,0,0,10,15,12,0,9,14,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step114291 : Forces 17 181 16 [1,3,0,0,10,15,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144948⟩, step144949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144951⟩, step144952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114292 : Forces 17 181 16 [1,3,0,0,10,0,12,15,9,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114293 : Forces 17 181 16 [1,3,0,0,10,0,12,0,9,14,8,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114294 : Forces 17 181 16 [1,3,0,0,10,0,12,0,9,14,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90671 : Forces 17 181 15 [1,3,0,0,10,0,12,0,9,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114289⟩, step114290⟩, True.intro⟩, step114291⟩, True.intro⟩, step114292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114293⟩, step114294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90672 : Forces 17 181 15 [1,3,0,0,10,0,12,0,9,0,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab36629264b41c992628f34618830c2),(370,p 0x35ad2e529221080c63091c318818c2)] ?_
  decide +kernel

theorem step90673 : Forces 17 181 15 [1,3,0,0,10,0,12,0,9,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(69,p 0x21418b3662925cb41c992628f34618830c2),(278,p 0x21418b3262925cb41c992628f34618830c2),(70,p 0x21418b3262925ca41c990628f2c518828c2),(139,p 0x21398b325a925ca41c990628f2c518828c2),(69,p 0x21398b325a925ca41c88e628d2c518828c2),(69,p 0x1b318b2e5a924c941c78e628b24418820c2),(903,p 0x1b318b2e5a924c841c78c628b1c318818c2),(70,p 0x19318b2e5a924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71712 : Forces 17 181 14 [1,3,0,0,10,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90667⟩, step90668⟩, True.intro⟩, step90669⟩, True.intro⟩, step90670⟩, True.intro⟩, step90671⟩, True.intro⟩, step90672⟩, step90673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53706 : Forces 17 181 13 [1,3,0,0,10,0,12,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71712
  decide +kernel

theorem step53707 : Forces 17 181 13 [1,3,0,0,10,0,0,12,9,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(278,p 0x861418b36629231482ea92628f34618830c2),(111,p 0x861418b3262922d482e992628f34618830c2),(333,p 0x861398b3262922d482a990628f2c518828c2),(56,p 0x859318b2e5a9229482678c628b24418820c2),(166,p 0x3ec98c59729492278c628b1c318818c2),(500,p 0x3ac98c59729492268c628b1c318818c2)] ?_
  decide +kernel

theorem step53708 : Forces 17 181 13 [1,3,0,0,10,0,0,0,9,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x861418b1cc50c624cae992628f34618830c2),(476,p 0x1f64c62c9a278c628b1c318818c2),(477,p 0x1d64c62c9a278c628b1c318818c2),(476,p 0x1d64c62c99e68c628b1c318818c2),(952,p 0x739c2108)] ?_
  decide +kernel

theorem step53709 : Forces 17 181 13 [1,3,0,0,10,0,0,0,9,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc524cae992628f34618830c2),(370,p 0x1ad69729492278c63091c318818c2),(741,p 0x39ce)] ?_
  decide +kernel

theorem step53710 : Forces 17 181 13 [1,3,0,0,10,0,0,0,9,0,8,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4283166cc524baa990628f2c518828c2),(1,p 0x42831664b524ba6990628d2c518828c2),(1,p 0x3263165cb5249a278c628b1c318818c2),(3,p 0x3263165ca5249a278c628b1c318818c2),(1,p 0x63185ca52499e68c628b1c318818c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step28846 : Forces 17 181 12 [1,3,0,0,10,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53703⟩, step53704⟩, True.intro⟩, step53705⟩, step53706⟩, step53707⟩, True.intro⟩, step53708⟩, True.intro⟩, step53709⟩, step53710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12046 : Forces 17 181 11 [1,3,0,0,10,0,0,0,9,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28846
  decide +kernel

end Pure17L181
