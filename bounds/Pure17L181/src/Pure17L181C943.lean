import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87866 : Forces 17 181 15 [1,3,0,0,0,8,12,0,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step87867 : Forces 17 181 15 [1,3,14,0,0,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step108401 : Forces 17 181 16 [1,3,0,14,0,8,12,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108402 : Forces 17 181 16 [1,3,15,14,0,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step108403 : Forces 17 181 16 [1,3,0,14,15,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2185062cd98a4972d07148309414420834618830c2),(416,p 0x10c27b1664c524b948389418420a34618830c2)] ?_
  decide +kernel

theorem step136637 : Forces 17 181 17 [1,3,0,14,0,8,12,15,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step136638 : Forces 17 181 17 [1,3,16,14,0,8,12,15,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136639 : Forces 17 181 17 [1,3,0,14,16,8,12,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430a0c59b314916a40b51c528c34618830c2),(555,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step136640 : Forces 17 181 17 [1,3,0,14,0,8,12,15,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136641 : Forces 17 181 17 [1,3,0,14,0,8,12,15,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136642 : Forces 17 181 17 [1,3,0,14,0,8,12,15,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108404 : Forces 17 181 16 [1,3,0,14,0,8,12,15,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136638⟩, True.intro⟩, step136639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136640⟩, True.intro⟩, step136641⟩, step136642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136643 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136644 : Forces 17 181 17 [1,3,16,14,0,8,12,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step136645 : Forces 17 181 17 [1,3,0,14,16,8,12,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136646 : Forces 17 181 17 [1,3,0,14,0,8,12,16,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(334,p 0x10ba6316318a1e314824418820c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step136647 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136648 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,15,9,0,16,6,5,2] [] Required := by
  refine priced 10002 [(167,p 0x85062c6b1431892e5a0e290626394834618830c2),(333,p 0x85062c6b1431892e5a0e290622394834618830c2),(250,p 0x427316318a2a4a0e25061e314824418820c2),(417,p 0x1b318b264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step108405 : Forces 17 181 16 [1,3,0,14,0,8,12,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136644⟩, True.intro⟩, step136645⟩, True.intro⟩, True.intro⟩, step136646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136647⟩, step136648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136649 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136650 : Forces 17 181 17 [1,3,16,14,0,8,12,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136651 : Forces 17 181 17 [1,3,0,14,16,8,12,0,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160894 : Forces 17 181 18 [1,3,0,14,0,8,12,16,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160895 : Forces 17 181 18 [1,3,17,14,0,8,12,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160896 : Forces 17 181 18 [1,3,0,14,17,8,12,16,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314916a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step160897 : Forces 17 181 18 [1,3,0,14,0,8,12,16,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160898 : Forces 17 181 18 [1,3,0,14,0,8,12,16,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136652 : Forces 17 181 17 [1,3,0,14,0,8,12,16,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160895⟩, True.intro⟩, step160896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160897⟩, True.intro⟩, True.intro⟩, step160898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160899 : Forces 17 181 18 [1,3,0,14,0,8,12,0,10,16,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160900 : Forces 17 181 18 [1,3,17,14,0,8,12,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step160901 : Forces 17 181 18 [1,3,0,14,17,8,12,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173435 : Forces 17 181 19 [1,3,0,14,0,8,12,17,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173436 : Forces 17 181 19 [1,3,18,14,0,8,12,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step173437 : Forces 17 181 19 [1,3,0,14,18,8,12,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step173438 : Forces 17 181 19 [1,3,0,14,0,8,12,17,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160902 : Forces 17 181 18 [1,3,0,14,0,8,12,17,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173436⟩, True.intro⟩, step173437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160903 : Forces 17 181 18 [1,3,0,14,0,8,12,0,10,16,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136653 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160900⟩, True.intro⟩, step160901⟩, True.intro⟩, True.intro⟩, step160902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136654 : Forces 17 181 17 [1,3,0,14,0,8,12,0,10,0,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108406 : Forces 17 181 16 [1,3,0,14,0,8,12,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136650⟩, True.intro⟩, step136651⟩, True.intro⟩, True.intro⟩, step136652⟩, True.intro⟩, step136653⟩, True.intro⟩, True.intro⟩, step136654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108407 : Forces 17 181 16 [1,3,0,14,0,8,12,0,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step87868 : Forces 17 181 15 [1,3,0,14,0,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108402⟩, True.intro⟩, step108403⟩, True.intro⟩, True.intro⟩, step108404⟩, True.intro⟩, step108405⟩, True.intro⟩, step108406⟩, step108407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87869 : Forces 17 181 15 [1,3,0,0,14,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0c59b31492e5a0e290612828f34618830c2),(370,p 0xd98c61729491084091c318818c2)] ?_
  decide +kernel

theorem step108408 : Forces 17 181 16 [1,3,0,0,0,8,12,14,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step108409 : Forces 17 181 16 [1,3,15,0,0,8,12,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step108410 : Forces 17 181 16 [1,3,0,15,0,8,12,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2185062cd98a48c5205a8e294626414834618830c2),(95,p 0x2185062cc98a48b5205a8e294626394834618830c2),(857,p 0x85d318b325a9229481e314824418820c2),(95,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step108411 : Forces 17 181 16 [1,3,0,0,15,8,12,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(222,p 0x42d98c5992d4914a40b24418820c2),(222,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step108412 : Forces 17 181 16 [1,3,0,0,0,8,12,14,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step108413 : Forces 17 181 16 [1,3,0,0,0,8,12,14,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108414 : Forces 17 181 16 [1,3,0,0,0,8,12,14,10,0,9,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87870 : Forces 17 181 15 [1,3,0,0,0,8,12,14,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108409⟩, step108410⟩, step108411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108412⟩, True.intro⟩, step108413⟩, step108414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108415 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step108416 : Forces 17 181 16 [1,3,15,0,0,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step136655 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136656 : Forces 17 181 17 [1,3,16,15,0,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136657 : Forces 17 181 17 [1,3,0,15,16,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136658 : Forces 17 181 17 [1,3,0,15,0,8,12,16,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(334,p 0x10ba6316318a1e314824418820c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step160904 : Forces 17 181 18 [1,3,0,15,0,8,12,0,10,14,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160905 : Forces 17 181 18 [1,3,17,15,0,8,12,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160906 : Forces 17 181 18 [1,3,0,15,17,8,12,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step160907 : Forces 17 181 18 [1,3,0,15,0,8,12,17,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step160908 : Forces 17 181 18 [1,3,0,15,0,8,12,0,10,14,9,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step136659 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160905⟩, True.intro⟩, step160906⟩, True.intro⟩, True.intro⟩, step160907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136660 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,14,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x85062c83143589325a0e2d062641483c618830c2),(714,p 0xc98c59321071a29481c318818c2),(1072,p 0x32631644841c314a1c318818c2)] ?_
  decide +kernel

theorem step108417 : Forces 17 181 16 [1,3,0,15,0,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136656⟩, True.intro⟩, step136657⟩, True.intro⟩, True.intro⟩, step136658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136659⟩, step136660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108418 : Forces 17 181 16 [1,3,0,0,15,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step108419 : Forces 17 181 16 [1,3,0,0,0,8,12,15,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 10007 [(163,p 0x861418b20c50e62463104d13c618830c2),(81,p 0x861418b1cc50c62463104d13c618830c2),(163,p 0x861418b1cc50c62463104d134618830c2),(406,p 0x216cc62c63143cd24418820c2),(813,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step108420 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,14,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step108421 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,14,9,0,15,6,5,2] [] Required := by
  refine priced 9996 [(123,p 0x10a0c590628731264b41c5a0c5533c718838c2),(247,p 0x10a0c58f6286b1264b41c5a0c4d134618830c2),(371,p 0x19318b26420e34b1c318818c2),(1358,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step87871 : Forces 17 181 15 [1,3,0,0,0,8,12,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108416⟩, step108417⟩, step108418⟩, True.intro⟩, True.intro⟩, step108419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108420⟩, step108421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108422 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step108423 : Forces 17 181 16 [1,3,15,0,0,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step136661 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136662 : Forces 17 181 17 [1,3,16,15,0,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136663 : Forces 17 181 17 [1,3,0,15,16,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x8506b083566cc524b96838a4184a0a34618830c2),(263,p 0x8506b0835664c524b948389418420a34618830c2),(527,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step160909 : Forces 17 181 18 [1,3,0,15,0,8,12,16,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160910 : Forces 17 181 18 [1,3,17,15,0,8,12,16,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step160911 : Forces 17 181 18 [1,3,0,15,17,8,12,16,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step160912 : Forces 17 181 18 [1,3,0,15,0,8,12,16,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160913 : Forces 17 181 18 [1,3,0,15,0,8,12,16,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136664 : Forces 17 181 17 [1,3,0,15,0,8,12,16,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160910⟩, True.intro⟩, step160911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160912⟩, True.intro⟩, True.intro⟩, step160913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160914 : Forces 17 181 18 [1,3,0,15,0,8,12,0,10,16,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160915 : Forces 17 181 18 [1,3,17,15,0,8,12,0,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step160916 : Forces 17 181 18 [1,3,0,15,17,8,12,0,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160917 : Forces 17 181 18 [1,3,0,15,0,8,12,17,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step160918 : Forces 17 181 18 [1,3,0,15,0,8,12,0,10,16,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step136665 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,16,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160915⟩, True.intro⟩, step160916⟩, True.intro⟩, True.intro⟩, step160917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136666 : Forces 17 181 17 [1,3,0,15,0,8,12,0,10,0,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step108424 : Forces 17 181 16 [1,3,0,15,0,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136662⟩, True.intro⟩, step136663⟩, True.intro⟩, True.intro⟩, step136664⟩, True.intro⟩, step136665⟩, True.intro⟩, True.intro⟩, step136666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108425 : Forces 17 181 16 [1,3,0,0,15,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step136667 : Forces 17 181 17 [1,3,0,0,0,8,12,15,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step136668 : Forces 17 181 17 [1,3,16,0,0,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160919 : Forces 17 181 18 [1,3,0,16,0,8,12,15,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160920 : Forces 17 181 18 [1,3,17,16,0,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 37 ?_
  decide +kernel

theorem step160921 : Forces 17 181 18 [1,3,0,16,17,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step160922 : Forces 17 181 18 [1,3,0,16,0,8,12,15,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step160923 : Forces 17 181 18 [1,3,0,16,0,8,12,15,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step136669 : Forces 17 181 17 [1,3,0,16,0,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160920⟩, True.intro⟩, step160921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160922⟩, True.intro⟩, True.intro⟩, step160923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136670 : Forces 17 181 17 [1,3,0,0,16,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc52462902d4714a30f34618830c2),(370,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step136671 : Forces 17 181 17 [1,3,0,0,0,8,12,15,10,16,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136672 : Forces 17 181 17 [1,3,0,0,0,8,12,15,10,0,9,14,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step108426 : Forces 17 181 16 [1,3,0,0,0,8,12,15,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136668⟩, step136669⟩, step136670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136671⟩, True.intro⟩, True.intro⟩, step136672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136673 : Forces 17 181 17 [1,3,0,0,0,8,12,0,10,15,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step136674 : Forces 17 181 17 [1,3,16,0,0,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160924 : Forces 17 181 18 [1,3,0,16,0,8,12,0,10,15,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160925 : Forces 17 181 18 [1,3,17,16,0,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160926 : Forces 17 181 18 [1,3,0,16,17,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step173439 : Forces 17 181 19 [1,3,0,16,0,8,12,17,10,15,9,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173440 : Forces 17 181 19 [1,3,18,16,0,8,12,17,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step173441 : Forces 17 181 19 [1,3,0,16,18,8,12,17,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step173442 : Forces 17 181 19 [1,3,0,16,0,8,12,17,10,15,9,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160927 : Forces 17 181 18 [1,3,0,16,0,8,12,17,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173440⟩, True.intro⟩, step173441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160928 : Forces 17 181 18 [1,3,0,16,0,8,12,0,10,15,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step136675 : Forces 17 181 17 [1,3,0,16,0,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160925⟩, True.intro⟩, step160926⟩, True.intro⟩, True.intro⟩, step160927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136676 : Forces 17 181 17 [1,3,0,0,16,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136677 : Forces 17 181 17 [1,3,0,0,0,8,12,16,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step136678 : Forces 17 181 17 [1,3,0,0,0,8,12,0,10,15,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step108427 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136674⟩, step136675⟩, step136676⟩, True.intro⟩, True.intro⟩, step136677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108428 : Forces 17 181 16 [1,3,0,0,0,8,12,0,10,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step87872 : Forces 17 181 15 [1,3,0,0,0,8,12,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108423⟩, step108424⟩, step108425⟩, True.intro⟩, True.intro⟩, step108426⟩, True.intro⟩, step108427⟩, True.intro⟩, True.intro⟩, step108428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87873 : Forces 17 181 15 [1,3,0,0,0,8,12,0,10,0,9,0,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71362 : Forces 17 181 14 [1,3,0,0,0,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87867⟩, step87868⟩, step87869⟩, True.intro⟩, True.intro⟩, step87870⟩, True.intro⟩, step87871⟩, True.intro⟩, step87872⟩, step87873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52527 : Forces 17 181 13 [1,3,0,0,0,8,12,0,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71362
  decide +kernel

theorem step87874 : Forces 17 181 15 [1,3,0,0,0,8,0,12,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step87875 : Forces 17 181 15 [1,3,14,0,0,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step108429 : Forces 17 181 16 [1,3,0,14,0,8,0,12,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step108430 : Forces 17 181 16 [1,3,15,14,0,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step108431 : Forces 17 181 16 [1,3,0,14,15,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062cd98a48c520b94730939439c834618830c2),(208,p 0x2185062cc98a48b520a92730839439c834618830c2),(417,p 0x10b6631664b52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step108432 : Forces 17 181 16 [1,3,0,14,0,8,15,12,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2185062cd98a48c5205a8e294626414834618830c2),(95,p 0x2185062cc98a48b5205a8e294626394834618830c2),(857,p 0x85d318b325a9229481e314824418820c2),(95,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step108433 : Forces 17 181 16 [1,3,0,14,0,8,0,12,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step136679 : Forces 17 181 17 [1,3,0,14,0,8,0,12,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step160929 : Forces 17 181 18 [1,3,16,14,0,8,0,12,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c520b9473131ca40c51862883142),(4,p 0x10a0d6106acd98a48b520b9473111ca40c51862883142),(12,p 0x10a0d60e6acd98a48b520a9273111ca40c51852882942),(8,p 0x109ad6192d4914a41320e61e2948),(4,p 0x35ad2e5292447398314a),(2,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step160930 : Forces 17 181 18 [1,3,16,14,17,8,0,12,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c8)] ?_
  decide +kernel

theorem step173443 : Forces 17 181 19 [1,3,16,14,0,8,17,12,10,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step173444 : Forces 17 181 19 [1,3,16,14,18,8,17,12,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c)] ?_
  decide +kernel

theorem step173445 : Forces 17 181 19 [1,3,16,14,0,8,17,12,10,18,9,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step173446 : Forces 17 181 19 [1,3,16,14,0,8,17,12,10,0,9,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160931 : Forces 17 181 18 [1,3,16,14,0,8,17,12,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173445⟩, True.intro⟩, True.intro⟩, step173446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160932 : Forces 17 181 18 [1,3,16,14,0,8,0,12,10,17,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58d6a8b9473111ca40c51862883142),(555,p 0x109ad61320e61a3148),(556,p 0x739c294a)] ?_
  decide +kernel

theorem step160933 : Forces 17 181 18 [1,3,16,14,0,8,0,12,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 2 4 12 16 30 ?_
  decide +kernel

theorem step136680 : Forces 17 181 17 [1,3,16,14,0,8,0,12,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160930⟩, True.intro⟩, step160931⟩, True.intro⟩, True.intro⟩, step160932⟩, True.intro⟩, True.intro⟩, step160933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136681 : Forces 17 181 17 [1,3,0,14,16,8,0,12,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step136682 : Forces 17 181 17 [1,3,0,14,0,8,16,12,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step136683 : Forces 17 181 17 [1,3,0,14,0,8,0,12,10,16,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab1ad51728e626394834618830c2),(555,p 0x109ad61320e61a314824418820c2)] ?_
  decide +kernel

theorem step136684 : Forces 17 181 17 [1,3,0,14,0,8,0,12,10,0,9,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step108434 : Forces 17 181 16 [1,3,0,14,0,8,0,12,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136680⟩, True.intro⟩, step136681⟩, True.intro⟩, step136682⟩, True.intro⟩, True.intro⟩, step136683⟩, True.intro⟩, True.intro⟩, step136684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108435 : Forces 17 181 16 [1,3,0,14,0,8,0,12,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10a0c59d314916a41728e626414834618830c2),(303,p 0x10a0c599314916a41524e622394834618830c2),(303,p 0x109ac5992d4916a41324e61e314824418820c2),(454,p 0xe98c5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step87876 : Forces 17 181 15 [1,3,0,14,0,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108430⟩, True.intro⟩, step108431⟩, True.intro⟩, step108432⟩, True.intro⟩, True.intro⟩, step108433⟩, True.intro⟩, step108434⟩, step108435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87877 : Forces 17 181 15 [1,3,0,0,14,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step87878 : Forces 17 181 15 [1,3,0,0,0,8,14,12,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step87879 : Forces 17 181 15 [1,3,0,0,0,8,0,12,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(45,p 0x430a0c58e628631231882e51cc4cf34618830c2),(450,p 0x430a0c58d628631231882e51cc4cf34618830c2),(46,p 0x430a0c58d628631231882e51cc44f34618830c2),(135,p 0x10ba6316318a2641cc3cd24418820c2),(315,p 0x10b66316318a2641cc34d24418820c2),(180,p 0x759318b2239cc3491c318818c2),(90,p 0x74c63039ce3491c318818c2)] ?_
  decide +kernel

theorem step108436 : Forces 17 181 16 [1,3,0,0,0,8,0,12,10,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629231482e51cc4cf34618830c2),(4,p 0x42835841ab3662922d482e51cc44f34618830c2),(12,p 0x42835839ab3662922d482a49cc44f34518828c2),(8,p 0x2135ac325a9229482641cc3cb24418820c2),(4,p 0x1ad69729492239cc3491c318818c2),(2,p 0x1ad68a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step108437 : Forces 17 181 16 [1,3,15,0,0,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452941ce7162108)] ?_
  decide +kernel

theorem step136685 : Forces 17 181 17 [1,3,0,15,0,8,0,12,10,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step136686 : Forces 17 181 17 [1,3,16,15,0,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step136687 : Forces 17 181 17 [1,3,0,15,16,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step160934 : Forces 17 181 18 [1,3,0,15,0,8,16,12,10,0,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160935 : Forces 17 181 18 [1,3,17,15,0,8,16,12,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step160936 : Forces 17 181 18 [1,3,0,15,17,8,16,12,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step160937 : Forces 17 181 18 [1,3,0,15,0,8,16,12,10,17,9,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step160938 : Forces 17 181 18 [1,3,0,15,0,8,16,12,10,0,9,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136688 : Forces 17 181 17 [1,3,0,15,0,8,16,12,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160935⟩, True.intro⟩, step160936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160937⟩, True.intro⟩, True.intro⟩, step160938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136689 : Forces 17 181 17 [1,3,0,15,0,8,0,12,10,16,9,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab1ad51728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step136690 : Forces 17 181 17 [1,3,0,15,0,8,0,12,10,0,9,14,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step108438 : Forces 17 181 16 [1,3,0,15,0,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136686⟩, True.intro⟩, step136687⟩, True.intro⟩, step136688⟩, True.intro⟩, True.intro⟩, step136689⟩, True.intro⟩, True.intro⟩, step136690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108439 : Forces 17 181 16 [1,3,0,0,15,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step108440 : Forces 17 181 16 [1,3,0,0,0,8,15,12,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step108441 : Forces 17 181 16 [1,3,0,0,0,8,0,12,10,15,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b0835639aa2e51cc44f34618830c2),(344,p 0x35ad2239cc3491c318818c2),(345,p 0x739c59218c6),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step108442 : Forces 17 181 16 [1,3,0,0,0,8,0,12,10,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629231482e51cc4cf34618830c2),(4,p 0x3662922d482e51cc44f34618830c2),(12,p 0x3662922d482a49cc44f34518828c2),(8,p 0x325a9229482641cc3cb24418820c2),(4,p 0x1729492239cc3491c318818c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step87880 : Forces 17 181 15 [1,3,0,0,0,8,0,12,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108437⟩, step108438⟩, step108439⟩, True.intro⟩, step108440⟩, True.intro⟩, True.intro⟩, step108441⟩, True.intro⟩, True.intro⟩, step108442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87881 : Forces 17 181 15 [1,3,0,0,0,8,0,12,10,0,9,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71363 : Forces 17 181 14 [1,3,0,0,0,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87875⟩, step87876⟩, step87877⟩, True.intro⟩, step87878⟩, True.intro⟩, True.intro⟩, step87879⟩, True.intro⟩, step87880⟩, step87881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52528 : Forces 17 181 13 [1,3,0,0,0,8,0,12,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71363
  decide +kernel

theorem step87882 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624cae51cc4cf34618830c2),(4,p 0x861418b1ac50c624bae51cc44f34618830c2),(12,p 0x861398b1ac50c624baa49cc44f34518828c2),(8,p 0x42d98c58c628aa641cc3cb24418820c2),(4,p 0x1b64c62c8a239cc3491c318818c2),(2,p 0x1b318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87883 : Forces 17 181 15 [1,3,14,0,0,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step108443 : Forces 17 181 16 [1,3,0,14,0,8,0,0,10,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step108444 : Forces 17 181 16 [1,3,15,14,0,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step136691 : Forces 17 181 17 [1,3,0,14,15,8,0,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318932b94730939439c834618830c2),(4,p 0x2185062c6b1431892eb94730839439c834618830c2),(12,p 0x2184e62c6b1431892ea92730839439c834518828c2),(8,p 0x85b318b18c5154c839839ca24418820c2),(4,p 0x1b64c62c8a239cc1c318818c2),(2,p 0x1b318c2239ce1c318818c2)] ?_
  decide +kernel

theorem step136692 : Forces 17 181 17 [1,3,16,14,15,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x2185062c6b14318932b94730939439c8),(137,p 0x2185062c6b1431892eb94730839439c8),(409,p 0x2184e62c6b1431892ea92730839439c8),(273,p 0x85b318b18c5154c839839ca),(136,p 0x1b64c62c8a239cc),(454,p 0x1b318c2239ce)] ?_
  decide +kernel

theorem step160939 : Forces 17 181 18 [1,3,0,14,15,8,16,0,10,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step160940 : Forces 17 181 18 [1,3,17,14,15,8,16,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step160941 : Forces 17 181 18 [1,3,0,14,15,8,16,17,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step160942 : Forces 17 181 18 [1,3,0,14,15,8,16,0,10,12,9,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c96838a4184a0a34618830c2),(666,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step160943 : Forces 17 181 18 [1,3,0,14,15,8,16,0,10,12,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136693 : Forces 17 181 17 [1,3,0,14,15,8,16,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160942⟩, step160943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136694 : Forces 17 181 17 [1,3,0,14,15,8,0,16,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10c28316398a18c48c620b94730939439c834618830c2),(476,p 0x216cc62c63144c839839ca24418820c2),(477,p 0x759318b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step136695 : Forces 17 181 17 [1,3,0,14,15,8,0,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 37 ?_
  decide +kernel

theorem step136696 : Forces 17 181 17 [1,3,0,14,15,8,0,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108445 : Forces 17 181 16 [1,3,0,14,15,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136693⟩, step136694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136695⟩, step136696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136697 : Forces 17 181 17 [1,3,0,14,0,8,15,0,10,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136698 : Forces 17 181 17 [1,3,16,14,0,8,15,0,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step160944 : Forces 17 181 18 [1,3,0,14,16,8,15,0,10,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step160945 : Forces 17 181 18 [1,3,17,14,16,8,15,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step160946 : Forces 17 181 18 [1,3,0,14,16,8,15,17,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step160947 : Forces 17 181 18 [1,3,0,14,16,8,15,0,10,12,9,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step160948 : Forces 17 181 18 [1,3,0,14,16,8,15,0,10,12,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step136699 : Forces 17 181 17 [1,3,0,14,16,8,15,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160947⟩, step160948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136700 : Forces 17 181 17 [1,3,0,14,0,8,15,16,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step160949 : Forces 17 181 18 [1,3,0,14,0,8,15,0,10,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160950 : Forces 17 181 18 [1,3,17,14,0,8,15,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step160951 : Forces 17 181 18 [1,3,0,14,17,8,15,0,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173447 : Forces 17 181 19 [1,3,0,14,0,8,15,17,10,12,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173448 : Forces 17 181 19 [1,3,18,14,0,8,15,17,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173449 : Forces 17 181 19 [1,3,0,14,18,8,15,17,10,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 32 ?_
  decide +kernel

theorem step173450 : Forces 17 181 19 [1,3,0,14,0,8,15,17,10,12,9,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step160952 : Forces 17 181 18 [1,3,0,14,0,8,15,17,10,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173448⟩, True.intro⟩, step173449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160953 : Forces 17 181 18 [1,3,0,14,0,8,15,0,10,12,9,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136701 : Forces 17 181 17 [1,3,0,14,0,8,15,0,10,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160950⟩, True.intro⟩, step160951⟩, True.intro⟩, True.intro⟩, step160952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136702 : Forces 17 181 17 [1,3,0,14,0,8,15,0,10,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step108446 : Forces 17 181 16 [1,3,0,14,0,8,15,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136698⟩, True.intro⟩, step136699⟩, True.intro⟩, True.intro⟩, step136700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136701⟩, step136702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108447 : Forces 17 181 16 [1,3,0,14,0,8,0,15,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(460,p 0x2185062c7314318918c41728e626394834618830c2),(574,p 0x85b318b18c51320e61e314824418820c2),(115,p 0x85b318b18c5111ce61a314824418820c2),(115,p 0xdb263163c7398314a1c318818c2)] ?_
  decide +kernel

theorem step108448 : Forces 17 181 16 [1,3,0,14,0,8,0,0,10,12,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735465728e622394834618830c2),(666,p 0x1ad6933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step108449 : Forces 17 181 16 [1,3,0,14,0,8,0,0,10,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87884 : Forces 17 181 15 [1,3,0,14,0,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108444⟩, True.intro⟩, step108445⟩, True.intro⟩, step108446⟩, step108447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108448⟩, step108449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87885 : Forces 17 181 15 [1,3,0,0,14,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step87886 : Forces 17 181 15 [1,3,0,0,0,8,14,0,10,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step87887 : Forces 17 181 15 [1,3,0,0,0,8,0,14,10,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c58e628631231882e51cc4cf34618830c2),(513,p 0x10b66316318a2641cc3cd24418820c2),(256,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step87888 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,12,9,14,0,6,5,2] [] Required := by
  refine priced 10007 [(278,p 0x42835841ab20d50d6a4cae51cc4cf34618830c2),(278,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(1111,p 0xd6b499e39cc3491c318818c2),(555,p 0x739c2108)] ?_
  decide +kernel

theorem step87889 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,12,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(65,p 0x21418b20c50e624cae59cc55134618830c2),(327,p 0x21418b1ec50d624cae51cc4cf34618830c2),(262,p 0xe98c58c628ba641cc3cd24418820c2),(588,p 0x64c62c9a239cc34b1c318818c2),(65,p 0x64c62c8a239cc3491c318818c2),(588,p 0xc63089e39cc3491c318818c2)] ?_
  decide +kernel

theorem step71364 : Forces 17 181 14 [1,3,0,0,0,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87883⟩, step87884⟩, step87885⟩, True.intro⟩, step87886⟩, step87887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87888⟩, step87889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52529 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71364
  decide +kernel

end Pure17L181
