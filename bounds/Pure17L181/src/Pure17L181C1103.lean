import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90506 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90507 : Forces 17 181 15 [1,3,14,0,0,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step113959 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113960 : Forces 17 181 16 [1,3,15,14,0,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step144479 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144480 : Forces 17 181 17 [1,3,16,14,15,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step144481 : Forces 17 181 17 [1,3,0,14,15,12,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x430a0c59b314918a40b51c528c3c618830c2),(357,p 0x430a0c59b314916a40b51c528c34618830c2),(179,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step167154 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167155 : Forces 17 181 18 [1,3,17,14,15,12,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step167156 : Forces 17 181 18 [1,3,0,14,15,12,9,17,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step167157 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,8,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167158 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x213d8b18c50c624b948389418420a2c518828c2),(385,p 0x3663164c941c420c24418820c2),(128,p 0x1b318b26420e24418820c2)] ?_
  decide +kernel

theorem step144482 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167157⟩, step167158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167159 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167160 : Forces 17 181 18 [1,3,17,14,15,12,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167161 : Forces 17 181 18 [1,3,0,14,15,12,9,17,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step167162 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167163 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 10 13 41 ?_
  decide +kernel

theorem step144483 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167161⟩, True.intro⟩, step167162⟩, True.intro⟩, True.intro⟩, step167163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144484 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113961 : Forces 17 181 16 [1,3,0,14,15,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144481⟩, True.intro⟩, step144482⟩, True.intro⟩, step144483⟩, step144484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144485 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144486 : Forces 17 181 17 [1,3,16,14,0,12,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step144487 : Forces 17 181 17 [1,3,0,14,16,12,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step144488 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step144489 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144490 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x42831664b5245a9029472239482c518828c2),(513,p 0xd98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step113962 : Forces 17 181 16 [1,3,0,14,0,12,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144486⟩, True.intro⟩, step144487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144488⟩, True.intro⟩, step144489⟩, step144490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144491 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144492 : Forces 17 181 17 [1,3,16,14,0,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step167164 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167165 : Forces 17 181 18 [1,3,17,14,16,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167166 : Forces 17 181 18 [1,3,0,14,16,12,9,17,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167167 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167168 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144493 : Forces 17 181 17 [1,3,0,14,16,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167167⟩, step167168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144494 : Forces 17 181 17 [1,3,0,14,0,12,9,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step167169 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167170 : Forces 17 181 18 [1,3,17,14,0,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175755 : Forces 17 181 19 [1,3,0,14,17,12,9,0,10,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175756 : Forces 17 181 19 [1,3,18,14,17,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step175757 : Forces 17 181 19 [1,3,0,14,17,12,9,18,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175758 : Forces 17 181 19 [1,3,0,14,17,12,9,0,10,15,8,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167171 : Forces 17 181 18 [1,3,0,14,17,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175759 : Forces 17 181 19 [1,3,0,14,0,12,9,17,10,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175760 : Forces 17 181 19 [1,3,18,14,0,12,9,17,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step175761 : Forces 17 181 19 [1,3,0,14,18,12,9,17,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175762 : Forces 17 181 19 [1,3,0,14,0,12,9,17,10,15,8,16,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step167172 : Forces 17 181 18 [1,3,0,14,0,12,9,17,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175760⟩, True.intro⟩, step175761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167173 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144495 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167170⟩, True.intro⟩, step167171⟩, True.intro⟩, True.intro⟩, step167172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144496 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(588,p 0x85062c6b1431892e520e25062239482c518828c2),(1177,p 0xc98c59321071a294824318818c2)] ?_
  decide +kernel

theorem step113963 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144492⟩, True.intro⟩, step144493⟩, True.intro⟩, True.intro⟩, step144494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144495⟩, step144496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144497 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144498 : Forces 17 181 17 [1,3,16,14,0,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step167174 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167175 : Forces 17 181 18 [1,3,17,14,16,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175763 : Forces 17 181 19 [1,3,0,14,16,12,9,17,10,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175764 : Forces 17 181 19 [1,3,18,14,16,12,9,17,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step175765 : Forces 17 181 19 [1,3,0,14,16,12,9,17,10,18,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175766 : Forces 17 181 19 [1,3,0,14,16,12,9,17,10,0,8,15,18,6,5,2] [] Required := by
  refine collision 4 8 10 16 54 ?_
  decide +kernel

theorem step167176 : Forces 17 181 18 [1,3,0,14,16,12,9,17,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175765⟩, True.intro⟩, True.intro⟩, step175766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175767 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,17,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175768 : Forces 17 181 19 [1,3,18,14,16,12,9,0,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step175769 : Forces 17 181 19 [1,3,0,14,16,12,9,18,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step175770 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,17,8,15,18,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc96838a4184a0a34618830c2),(4,p 0xb96838a418420a34618830c2),(12,p 0xb948389418420a34518828c2),(8,p 0x54941c420c24418820c2),(4,p 0x22420e1c318818c2),(2,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step167177 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,17,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167178 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144499 : Forces 17 181 17 [1,3,0,14,16,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167176⟩, True.intro⟩, step167177⟩, True.intro⟩, True.intro⟩, step167178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167179 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167180 : Forces 17 181 18 [1,3,17,14,0,12,9,16,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step175771 : Forces 17 181 19 [1,3,0,14,17,12,9,16,10,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175772 : Forces 17 181 19 [1,3,18,14,17,12,9,16,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step175773 : Forces 17 181 19 [1,3,0,14,17,12,9,16,10,18,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step175774 : Forces 17 181 19 [1,3,0,14,17,12,9,16,10,0,8,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167181 : Forces 17 181 18 [1,3,0,14,17,12,9,16,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175773⟩, True.intro⟩, True.intro⟩, step175774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167182 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167183 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144500 : Forces 17 181 17 [1,3,0,14,0,12,9,16,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167180⟩, True.intro⟩, step167181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167182⟩, True.intro⟩, True.intro⟩, step167183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167184 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167185 : Forces 17 181 18 [1,3,17,14,0,12,9,0,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step175775 : Forces 17 181 19 [1,3,0,14,17,12,9,0,10,16,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175776 : Forces 17 181 19 [1,3,18,14,17,12,9,0,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step175777 : Forces 17 181 19 [1,3,0,14,17,12,9,18,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175778 : Forces 17 181 19 [1,3,0,14,17,12,9,0,10,16,8,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167186 : Forces 17 181 18 [1,3,0,14,17,12,9,0,10,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167187 : Forces 17 181 18 [1,3,0,14,0,12,9,17,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step167188 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144501 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167185⟩, True.intro⟩, step167186⟩, True.intro⟩, True.intro⟩, step167187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144502 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113964 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144498⟩, True.intro⟩, step144499⟩, True.intro⟩, True.intro⟩, step144500⟩, True.intro⟩, step144501⟩, True.intro⟩, True.intro⟩, step144502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113965 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90508 : Forces 17 181 15 [1,3,0,14,0,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113960⟩, True.intro⟩, step113961⟩, True.intro⟩, True.intro⟩, step113962⟩, True.intro⟩, step113963⟩, True.intro⟩, step113964⟩, step113965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113966 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step113967 : Forces 17 181 16 [1,3,15,0,14,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step144503 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144504 : Forces 17 181 17 [1,3,16,15,14,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step144505 : Forces 17 181 17 [1,3,0,15,14,12,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step144506 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167189 : Forces 17 181 18 [1,3,0,15,14,12,9,0,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167190 : Forces 17 181 18 [1,3,17,15,14,12,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167191 : Forces 17 181 18 [1,3,0,15,14,12,9,17,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step167192 : Forces 17 181 18 [1,3,0,15,14,12,9,0,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167193 : Forces 17 181 18 [1,3,0,15,14,12,9,0,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 3 6 10 13 41 ?_
  decide +kernel

theorem step144507 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167191⟩, True.intro⟩, step167192⟩, True.intro⟩, True.intro⟩, step167193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144508 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113968 : Forces 17 181 16 [1,3,0,15,14,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144505⟩, True.intro⟩, step144506⟩, True.intro⟩, step144507⟩, step144508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113969 : Forces 17 181 16 [1,3,0,0,14,12,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10c283166cc5245a902d4714a31134618830c2),(666,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step144509 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144510 : Forces 17 181 17 [1,3,16,0,14,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step167194 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167195 : Forces 17 181 18 [1,3,17,16,14,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step167196 : Forces 17 181 18 [1,3,0,16,14,12,9,17,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167197 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167198 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144511 : Forces 17 181 17 [1,3,0,16,14,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167197⟩, step167198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144512 : Forces 17 181 17 [1,3,0,0,14,12,9,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step167199 : Forces 17 181 18 [1,3,0,0,14,12,9,0,10,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167200 : Forces 17 181 18 [1,3,17,0,14,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175779 : Forces 17 181 19 [1,3,0,17,14,12,9,0,10,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175780 : Forces 17 181 19 [1,3,18,17,14,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step175781 : Forces 17 181 19 [1,3,0,17,14,12,9,18,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175782 : Forces 17 181 19 [1,3,0,17,14,12,9,0,10,15,8,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167201 : Forces 17 181 18 [1,3,0,17,14,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167202 : Forces 17 181 18 [1,3,0,0,14,12,9,17,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step167203 : Forces 17 181 18 [1,3,0,0,14,12,9,0,10,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144513 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167200⟩, step167201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144514 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64c62c990838b1c318818c2)] ?_
  decide +kernel

theorem step113970 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144510⟩, step144511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144513⟩, step144514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144515 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step144516 : Forces 17 181 17 [1,3,16,0,14,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step167204 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167205 : Forces 17 181 18 [1,3,17,16,14,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167206 : Forces 17 181 18 [1,3,0,16,14,12,9,17,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step167207 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step167208 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144517 : Forces 17 181 17 [1,3,0,16,14,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167206⟩, True.intro⟩, step167207⟩, True.intro⟩, True.intro⟩, step167208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144518 : Forces 17 181 17 [1,3,0,0,14,12,9,16,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step144519 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step144520 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step113971 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144516⟩, step144517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144518⟩, True.intro⟩, step144519⟩, True.intro⟩, True.intro⟩, step144520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113972 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90509 : Forces 17 181 15 [1,3,0,0,14,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113967⟩, step113968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113969⟩, True.intro⟩, step113970⟩, True.intro⟩, step113971⟩, step113972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113973 : Forces 17 181 16 [1,3,0,0,0,12,9,14,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step113974 : Forces 17 181 16 [1,3,15,0,0,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step144521 : Forces 17 181 17 [1,3,0,15,0,12,9,14,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144522 : Forces 17 181 17 [1,3,16,15,0,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step144523 : Forces 17 181 17 [1,3,0,15,16,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step144524 : Forces 17 181 17 [1,3,0,15,0,12,9,14,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step144525 : Forces 17 181 17 [1,3,0,15,0,12,9,14,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step144526 : Forces 17 181 17 [1,3,0,15,0,12,9,14,10,0,8,0,16,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42831664b5245a9029472239482c518828c2),(1333,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step113975 : Forces 17 181 16 [1,3,0,15,0,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144522⟩, True.intro⟩, step144523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144524⟩, True.intro⟩, step144525⟩, step144526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113976 : Forces 17 181 16 [1,3,0,0,15,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 250 [(2,p 0x10c283166cc52462902d4716a31134618830c2),(9,p 0x10c2831664c5245a902d4714a31134618830c2),(7,p 0x10c2831664c5245a902d4714a30f34518828c2),(1,p 0x2164c62cb96a48b24418820c2),(14,p 0x1d64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step113977 : Forces 17 181 16 [1,3,0,0,0,12,9,14,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step113978 : Forces 17 181 16 [1,3,0,0,0,12,9,14,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step113979 : Forces 17 181 16 [1,3,0,0,0,12,9,14,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90510 : Forces 17 181 15 [1,3,0,0,0,12,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113974⟩, step113975⟩, step113976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113977⟩, True.intro⟩, step113978⟩, step113979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113980 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step113981 : Forces 17 181 16 [1,3,15,0,0,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step144527 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144528 : Forces 17 181 17 [1,3,16,15,0,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step167209 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167210 : Forces 17 181 18 [1,3,17,15,16,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step175783 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,14,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175784 : Forces 17 181 19 [1,3,18,15,16,12,9,17,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175785 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,14,8,18,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step175786 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,14,8,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167211 : Forces 17 181 18 [1,3,0,15,16,12,9,17,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175785⟩, step175786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175787 : Forces 17 181 19 [1,3,0,15,16,12,9,0,10,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175788 : Forces 17 181 19 [1,3,18,15,16,12,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175789 : Forces 17 181 19 [1,3,0,15,16,12,9,18,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175790 : Forces 17 181 19 [1,3,0,15,16,12,9,0,10,14,8,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167212 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167213 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,14,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144529 : Forces 17 181 17 [1,3,0,15,16,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167212⟩, step167213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144530 : Forces 17 181 17 [1,3,0,15,0,12,9,16,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b20c50e624631031872a49483c718838c2),(3,p 0x10b66316318a1e294824418820c2),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step144531 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144532 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113982 : Forces 17 181 16 [1,3,0,15,0,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144528⟩, True.intro⟩, step144529⟩, True.intro⟩, True.intro⟩, step144530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144531⟩, step144532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144533 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144534 : Forces 17 181 17 [1,3,16,0,15,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step167214 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167215 : Forces 17 181 18 [1,3,17,16,15,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167216 : Forces 17 181 18 [1,3,0,16,15,12,9,17,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step175791 : Forces 17 181 19 [1,3,0,16,15,12,9,0,10,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175792 : Forces 17 181 19 [1,3,18,16,15,12,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175793 : Forces 17 181 19 [1,3,0,16,15,12,9,18,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175794 : Forces 17 181 19 [1,3,0,16,15,12,9,0,10,14,8,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167217 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167218 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,14,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step144535 : Forces 17 181 17 [1,3,0,16,15,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167217⟩, step167218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144536 : Forces 17 181 17 [1,3,0,0,15,12,9,16,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10c28316358a18c48f2c518828c2),(1905,p 0x3ac98c5891c318818c2)] ?_
  decide +kernel

theorem step144537 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144538 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113983 : Forces 17 181 16 [1,3,0,0,15,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144534⟩, step144535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144537⟩, step144538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113984 : Forces 17 181 16 [1,3,0,0,0,12,9,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step113985 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(769,p 0xd6b442102c91c318818c2),(513,p 0x84202108)] ?_
  decide +kernel

theorem step113986 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,14,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90511 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113981⟩, step113982⟩, step113983⟩, True.intro⟩, True.intro⟩, step113984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113985⟩, step113986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113987 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step113988 : Forces 17 181 16 [1,3,15,0,0,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step144539 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144540 : Forces 17 181 17 [1,3,16,15,0,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step167219 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167220 : Forces 17 181 18 [1,3,17,15,16,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175795 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,0,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175796 : Forces 17 181 19 [1,3,18,15,16,12,9,17,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175797 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,18,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175798 : Forces 17 181 19 [1,3,0,15,16,12,9,17,10,0,8,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167221 : Forces 17 181 18 [1,3,0,15,16,12,9,17,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175797⟩, True.intro⟩, True.intro⟩, step175798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175799 : Forces 17 181 19 [1,3,0,15,16,12,9,0,10,17,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175800 : Forces 17 181 19 [1,3,18,15,16,12,9,0,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175801 : Forces 17 181 19 [1,3,0,15,16,12,9,18,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175802 : Forces 17 181 19 [1,3,0,15,16,12,9,0,10,17,8,14,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167222 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,17,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167223 : Forces 17 181 18 [1,3,0,15,16,12,9,0,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144541 : Forces 17 181 17 [1,3,0,15,16,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167221⟩, True.intro⟩, step167222⟩, True.intro⟩, True.intro⟩, step167223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167224 : Forces 17 181 18 [1,3,0,15,0,12,9,16,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167225 : Forces 17 181 18 [1,3,17,15,0,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 35 ?_
  decide +kernel

theorem step175803 : Forces 17 181 19 [1,3,0,15,17,12,9,16,10,0,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175804 : Forces 17 181 19 [1,3,18,15,17,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175805 : Forces 17 181 19 [1,3,0,15,17,12,9,16,10,18,8,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step175806 : Forces 17 181 19 [1,3,0,15,17,12,9,16,10,0,8,14,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step167226 : Forces 17 181 18 [1,3,0,15,17,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175805⟩, True.intro⟩, True.intro⟩, step175806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167227 : Forces 17 181 18 [1,3,0,15,0,12,9,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167228 : Forces 17 181 18 [1,3,0,15,0,12,9,16,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 37 ?_
  decide +kernel

theorem step144542 : Forces 17 181 17 [1,3,0,15,0,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167225⟩, True.intro⟩, step167226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167227⟩, True.intro⟩, True.intro⟩, step167228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167229 : Forces 17 181 18 [1,3,0,15,0,12,9,0,10,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step167230 : Forces 17 181 18 [1,3,17,15,0,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167231 : Forces 17 181 18 [1,3,0,15,17,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step167232 : Forces 17 181 18 [1,3,0,15,0,12,9,17,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step167233 : Forces 17 181 18 [1,3,0,15,0,12,9,0,10,16,8,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step144543 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167230⟩, True.intro⟩, step167231⟩, True.intro⟩, True.intro⟩, step167232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144544 : Forces 17 181 17 [1,3,0,15,0,12,9,0,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113989 : Forces 17 181 16 [1,3,0,15,0,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144540⟩, True.intro⟩, step144541⟩, True.intro⟩, True.intro⟩, step144542⟩, True.intro⟩, step144543⟩, True.intro⟩, True.intro⟩, step144544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144545 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step144546 : Forces 17 181 17 [1,3,16,0,15,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step167234 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167235 : Forces 17 181 18 [1,3,17,16,15,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step167236 : Forces 17 181 18 [1,3,0,16,15,12,9,17,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step167237 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167238 : Forces 17 181 18 [1,3,0,16,15,12,9,0,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step144547 : Forces 17 181 17 [1,3,0,16,15,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167236⟩, True.intro⟩, step167237⟩, True.intro⟩, True.intro⟩, step167238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167239 : Forces 17 181 18 [1,3,0,0,15,12,9,16,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a30f34618830c2),(4,p 0x8506b083566cc5245a902d4714a30f34618830c2),(12,p 0x42835839ab3662922d4814a38f34518828c2),(8,p 0x109ad6192d4914a40b24418820c2),(4,p 0xd6b4b94a4891c318818c2),(2,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step167240 : Forces 17 181 18 [1,3,17,0,15,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175807 : Forces 17 181 19 [1,3,0,17,15,12,9,16,10,0,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c34618830c2),(12,p 0x10a0d60e6acd98a48b520528e34518828c2),(8,p 0x426b5864b524529024418820c2),(4,p 0x35ad2e52921c318818c2),(2,p 0xd6b452941c318818c2)] ?_
  decide +kernel

theorem step175808 : Forces 17 181 19 [1,3,18,17,15,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175809 : Forces 17 181 19 [1,3,0,17,15,12,9,16,10,18,8,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step175810 : Forces 17 181 19 [1,3,0,17,15,12,9,16,10,0,8,14,18,6,5,2] [] Required := by
  refine collision 3 5 11 13 32 ?_
  decide +kernel

theorem step167241 : Forces 17 181 18 [1,3,0,17,15,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175809⟩, True.intro⟩, True.intro⟩, step175810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167242 : Forces 17 181 18 [1,3,0,0,15,12,9,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167243 : Forces 17 181 18 [1,3,0,0,15,12,9,16,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 37 ?_
  decide +kernel

theorem step144548 : Forces 17 181 17 [1,3,0,0,15,12,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167240⟩, step167241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167242⟩, True.intro⟩, True.intro⟩, step167243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167244 : Forces 17 181 18 [1,3,0,0,15,12,9,0,10,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step167245 : Forces 17 181 18 [1,3,17,0,15,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175811 : Forces 17 181 19 [1,3,0,17,15,12,9,0,10,16,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175812 : Forces 17 181 19 [1,3,18,17,15,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175813 : Forces 17 181 19 [1,3,0,17,15,12,9,18,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 44 ?_
  decide +kernel

theorem step175814 : Forces 17 181 19 [1,3,0,17,15,12,9,0,10,16,8,14,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step167246 : Forces 17 181 18 [1,3,0,17,15,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167247 : Forces 17 181 18 [1,3,0,0,15,12,9,17,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step167248 : Forces 17 181 18 [1,3,0,0,15,12,9,0,10,16,8,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290612828f34618830c2),(4,p 0x2e5a0e290610828f34618830c2),(12,p 0x2e520e250610828f34518828c2),(8,p 0x15250710830b24418820c2),(4,p 0x89083891c318818c2),(2,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step144549 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step167244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167245⟩, step167246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144550 : Forces 17 181 17 [1,3,0,0,15,12,9,0,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113990 : Forces 17 181 16 [1,3,0,0,15,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144546⟩, step144547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144548⟩, True.intro⟩, step144549⟩, True.intro⟩, True.intro⟩, step144550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113991 : Forces 17 181 16 [1,3,0,0,0,12,9,15,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106acc98a48b5205a8e44f2c518828c2),(769,p 0xd6b45a942c91c318818c2),(770,p 0xa52859218c6),(769,p 0x162108)] ?_
  decide +kernel

theorem step113992 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,15,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(256,p 0x35ad26420e2c91c318818c2),(513,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step113993 : Forces 17 181 16 [1,3,0,0,0,12,9,0,10,0,8,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90512 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113988⟩, step113989⟩, step113990⟩, True.intro⟩, True.intro⟩, step113991⟩, True.intro⟩, step113992⟩, True.intro⟩, True.intro⟩, step113993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90513 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71692 : Forces 17 181 14 [1,3,0,0,0,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90507⟩, step90508⟩, step90509⟩, True.intro⟩, True.intro⟩, step90510⟩, True.intro⟩, step90511⟩, True.intro⟩, step90512⟩, step90513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53634 : Forces 17 181 13 [1,3,0,0,0,12,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71692
  decide +kernel

theorem step53635 : Forces 17 181 13 [1,3,0,0,0,0,9,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(115,p 0x861418b326292314816a3954d134618830c2),(115,p 0x861418b3262922d4816a39344f2c518828c2),(575,p 0x861398b3262922d4816a39344f2c518828c2),(229,p 0x216cc62cb96a4913cb24418820c2),(115,p 0x1b64c62cb94a48f3491c318818c2),(230,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
