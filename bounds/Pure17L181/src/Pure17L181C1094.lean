import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90354 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90355 : Forces 17 181 15 [1,3,14,0,0,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step113588 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113589 : Forces 17 181 16 [1,3,15,14,0,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step143939 : Forces 17 181 17 [1,3,0,14,15,9,12,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step143940 : Forces 17 181 17 [1,3,16,14,15,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step143941 : Forces 17 181 17 [1,3,0,14,15,9,12,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step143942 : Forces 17 181 17 [1,3,0,14,15,9,12,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143943 : Forces 17 181 17 [1,3,0,14,15,9,12,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step143944 : Forces 17 181 17 [1,3,0,14,15,9,12,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113590 : Forces 17 181 16 [1,3,0,14,15,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143941⟩, True.intro⟩, step143942⟩, True.intro⟩, step143943⟩, step143944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143945 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143946 : Forces 17 181 17 [1,3,16,14,0,9,12,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step143947 : Forces 17 181 17 [1,3,0,14,16,9,12,15,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step166679 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166680 : Forces 17 181 18 [1,3,17,14,0,9,12,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step166681 : Forces 17 181 18 [1,3,0,14,17,9,12,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step166682 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,16,8,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step166683 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,16,8,0,17,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x85062c6b1431892239482c518828c2),(4,p 0x3a6316318a1e314824418820c2)] ?_
  decide +kernel

theorem step143948 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166680⟩, True.intro⟩, step166681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166682⟩, step166683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166684 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166685 : Forces 17 181 18 [1,3,17,14,0,9,12,15,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166686 : Forces 17 181 18 [1,3,0,14,17,9,12,15,10,0,8,16,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166687 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step166688 : Forces 17 181 18 [1,3,0,14,0,9,12,15,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step143949 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166685⟩, True.intro⟩, step166686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166687⟩, True.intro⟩, True.intro⟩, step166688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143950 : Forces 17 181 17 [1,3,0,14,0,9,12,15,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113591 : Forces 17 181 16 [1,3,0,14,0,9,12,15,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143946⟩, True.intro⟩, step143947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143948⟩, True.intro⟩, step143949⟩, step143950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143951 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143952 : Forces 17 181 17 [1,3,16,14,0,9,12,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step143953 : Forces 17 181 17 [1,3,0,14,16,9,12,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step166689 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166690 : Forces 17 181 18 [1,3,17,14,0,9,12,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166691 : Forces 17 181 18 [1,3,0,14,17,9,12,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step166692 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,15,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step166693 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,15,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143954 : Forces 17 181 17 [1,3,0,14,0,9,12,16,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166690⟩, True.intro⟩, step166691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166692⟩, step166693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166694 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166695 : Forces 17 181 18 [1,3,17,14,0,9,12,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step175595 : Forces 17 181 19 [1,3,0,14,17,9,12,0,10,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175596 : Forces 17 181 19 [1,3,18,14,17,9,12,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step175597 : Forces 17 181 19 [1,3,0,14,17,9,12,18,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step175598 : Forces 17 181 19 [1,3,0,14,17,9,12,0,10,15,8,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166696 : Forces 17 181 18 [1,3,0,14,17,9,12,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166697 : Forces 17 181 18 [1,3,0,14,0,9,12,17,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step166698 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step143955 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166695⟩, True.intro⟩, step166696⟩, True.intro⟩, True.intro⟩, step166697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143956 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 10007 [(385,p 0x85062c83143989325a0e2d0626394834618830c2),(1346,p 0xc98c59321071a294824318818c2)] ?_
  decide +kernel

theorem step113592 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143952⟩, True.intro⟩, step143953⟩, True.intro⟩, True.intro⟩, step143954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143955⟩, step143956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143957 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143958 : Forces 17 181 17 [1,3,16,14,0,9,12,0,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step166699 : Forces 17 181 18 [1,3,0,14,16,9,12,0,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step166700 : Forces 17 181 18 [1,3,17,14,16,9,12,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166701 : Forces 17 181 18 [1,3,0,14,16,9,12,17,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step166702 : Forces 17 181 18 [1,3,0,14,16,9,12,0,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step166703 : Forces 17 181 18 [1,3,0,14,16,9,12,0,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143959 : Forces 17 181 17 [1,3,0,14,16,9,12,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166701⟩, True.intro⟩, step166702⟩, True.intro⟩, True.intro⟩, step166703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166704 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166705 : Forces 17 181 18 [1,3,17,14,0,9,12,16,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166706 : Forces 17 181 18 [1,3,0,14,17,9,12,16,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step175599 : Forces 17 181 19 [1,3,0,14,0,9,12,16,10,17,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175600 : Forces 17 181 19 [1,3,18,14,0,9,12,16,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step175601 : Forces 17 181 19 [1,3,0,14,18,9,12,16,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step175602 : Forces 17 181 19 [1,3,0,14,0,9,12,16,10,17,8,15,18,6,5,2] [] Required := by
  refine collision 5 9 10 14 47 ?_
  decide +kernel

theorem step166707 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,17,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175600⟩, True.intro⟩, step175601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166708 : Forces 17 181 18 [1,3,0,14,0,9,12,16,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143960 : Forces 17 181 17 [1,3,0,14,0,9,12,16,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166705⟩, True.intro⟩, step166706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166707⟩, True.intro⟩, True.intro⟩, step166708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166709 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166710 : Forces 17 181 18 [1,3,17,14,0,9,12,0,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step166711 : Forces 17 181 18 [1,3,0,14,17,9,12,0,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step166712 : Forces 17 181 18 [1,3,0,14,0,9,12,17,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step166713 : Forces 17 181 18 [1,3,0,14,0,9,12,0,10,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143961 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166710⟩, True.intro⟩, step166711⟩, True.intro⟩, True.intro⟩, step166712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143962 : Forces 17 181 17 [1,3,0,14,0,9,12,0,10,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113593 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143958⟩, True.intro⟩, step143959⟩, True.intro⟩, True.intro⟩, step143960⟩, True.intro⟩, step143961⟩, True.intro⟩, True.intro⟩, step143962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113594 : Forces 17 181 16 [1,3,0,14,0,9,12,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90356 : Forces 17 181 15 [1,3,0,14,0,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113589⟩, True.intro⟩, step113590⟩, True.intro⟩, True.intro⟩, step113591⟩, True.intro⟩, step113592⟩, True.intro⟩, step113593⟩, step113594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113595 : Forces 17 181 16 [1,3,0,0,14,9,12,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step113596 : Forces 17 181 16 [1,3,15,0,14,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step143963 : Forces 17 181 17 [1,3,0,15,14,9,12,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step143964 : Forces 17 181 17 [1,3,16,15,14,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step143965 : Forces 17 181 17 [1,3,0,15,14,9,12,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step166714 : Forces 17 181 18 [1,3,0,15,14,9,12,0,10,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166715 : Forces 17 181 18 [1,3,17,15,14,9,12,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166716 : Forces 17 181 18 [1,3,0,15,14,9,12,17,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step166717 : Forces 17 181 18 [1,3,0,15,14,9,12,0,10,16,8,17,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8b96838a4184a0a34618830c2),(370,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step166718 : Forces 17 181 18 [1,3,0,15,14,9,12,0,10,16,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step143966 : Forces 17 181 17 [1,3,0,15,14,9,12,0,10,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166717⟩, step166718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143967 : Forces 17 181 17 [1,3,0,15,14,9,12,0,10,0,8,16,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step143968 : Forces 17 181 17 [1,3,0,15,14,9,12,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113597 : Forces 17 181 16 [1,3,0,15,14,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143965⟩, True.intro⟩, step143966⟩, True.intro⟩, step143967⟩, step143968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113598 : Forces 17 181 16 [1,3,0,0,14,9,12,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(222,p 0x42d98c5992d4914a40b24418820c2),(222,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step113599 : Forces 17 181 16 [1,3,0,0,14,9,12,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step113600 : Forces 17 181 16 [1,3,0,0,14,9,12,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step113601 : Forces 17 181 16 [1,3,0,0,14,9,12,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90357 : Forces 17 181 15 [1,3,0,0,14,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113596⟩, step113597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113598⟩, True.intro⟩, step113599⟩, True.intro⟩, step113600⟩, step113601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113602 : Forces 17 181 16 [1,3,0,0,0,9,12,14,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step113603 : Forces 17 181 16 [1,3,15,0,0,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step143969 : Forces 17 181 17 [1,3,0,15,0,9,12,14,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143970 : Forces 17 181 17 [1,3,16,15,0,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step143971 : Forces 17 181 17 [1,3,0,15,16,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step143972 : Forces 17 181 17 [1,3,0,15,0,9,12,14,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step143973 : Forces 17 181 17 [1,3,0,15,0,9,12,14,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step143974 : Forces 17 181 17 [1,3,0,15,0,9,12,14,10,0,8,0,16,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x85062cd98a48b5205a8e294622394834618830c2),(666,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step113604 : Forces 17 181 16 [1,3,0,15,0,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143970⟩, True.intro⟩, step143971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143972⟩, True.intro⟩, step143973⟩, step143974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113605 : Forces 17 181 16 [1,3,0,0,15,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step113606 : Forces 17 181 16 [1,3,0,0,0,9,12,14,10,15,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step143975 : Forces 17 181 17 [1,3,0,0,0,9,12,14,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step143976 : Forces 17 181 17 [1,3,16,0,0,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a162108)] ?_
  decide +kernel

theorem step166719 : Forces 17 181 18 [1,3,0,16,0,9,12,14,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166720 : Forces 17 181 18 [1,3,17,16,0,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 36 ?_
  decide +kernel

theorem step166721 : Forces 17 181 18 [1,3,0,16,17,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step166722 : Forces 17 181 18 [1,3,0,16,0,9,12,14,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step166723 : Forces 17 181 18 [1,3,0,16,0,9,12,14,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143977 : Forces 17 181 17 [1,3,0,16,0,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166720⟩, True.intro⟩, step166721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166722⟩, True.intro⟩, True.intro⟩, step166723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143978 : Forces 17 181 17 [1,3,0,0,16,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc52462902d4714a30f34618830c2),(370,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step143979 : Forces 17 181 17 [1,3,0,0,0,9,12,14,10,16,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step143980 : Forces 17 181 17 [1,3,0,0,0,9,12,14,10,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 9 10 14 45 ?_
  decide +kernel

theorem step113607 : Forces 17 181 16 [1,3,0,0,0,9,12,14,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143976⟩, step143977⟩, step143978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143979⟩, True.intro⟩, True.intro⟩, step143980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113608 : Forces 17 181 16 [1,3,0,0,0,9,12,14,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90358 : Forces 17 181 15 [1,3,0,0,0,9,12,14,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113603⟩, step113604⟩, step113605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113606⟩, True.intro⟩, step113607⟩, step113608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113609 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step113610 : Forces 17 181 16 [1,3,15,0,0,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step143981 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143982 : Forces 17 181 17 [1,3,16,15,0,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420294a)] ?_
  decide +kernel

theorem step166724 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166725 : Forces 17 181 18 [1,3,17,15,16,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step175603 : Forces 17 181 19 [1,3,0,15,16,9,12,17,10,14,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step175604 : Forces 17 181 19 [1,3,18,15,16,9,12,17,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175605 : Forces 17 181 19 [1,3,0,15,16,9,12,17,10,14,8,18,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step175606 : Forces 17 181 19 [1,3,0,15,16,9,12,17,10,14,8,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166726 : Forces 17 181 18 [1,3,0,15,16,9,12,17,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175605⟩, step175606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166727 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step166728 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,14,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step143983 : Forces 17 181 17 [1,3,0,15,16,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166727⟩, step166728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166729 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166730 : Forces 17 181 18 [1,3,17,15,0,9,12,16,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step166731 : Forces 17 181 18 [1,3,0,15,17,9,12,16,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 32 ?_
  decide +kernel

theorem step175607 : Forces 17 181 19 [1,3,0,15,0,9,12,16,10,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175608 : Forces 17 181 19 [1,3,18,15,0,9,12,16,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175609 : Forces 17 181 19 [1,3,0,15,18,9,12,16,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175610 : Forces 17 181 19 [1,3,0,15,0,9,12,16,10,14,8,17,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step166732 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175608⟩, True.intro⟩, step175609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166733 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,14,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143984 : Forces 17 181 17 [1,3,0,15,0,9,12,16,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166730⟩, True.intro⟩, step166731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166732⟩, step166733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143985 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143986 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113611 : Forces 17 181 16 [1,3,0,15,0,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143982⟩, True.intro⟩, step143983⟩, True.intro⟩, True.intro⟩, step143984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143985⟩, step143986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113612 : Forces 17 181 16 [1,3,0,0,15,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step113613 : Forces 17 181 16 [1,3,0,0,0,9,12,15,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step113614 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(769,p 0xd6b442102c91c318818c2),(513,p 0x84202108)] ?_
  decide +kernel

theorem step113615 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,14,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90359 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113610⟩, step113611⟩, step113612⟩, True.intro⟩, True.intro⟩, step113613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113614⟩, step113615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113616 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step113617 : Forces 17 181 16 [1,3,15,0,0,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step143987 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143988 : Forces 17 181 17 [1,3,16,15,0,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step166734 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step166735 : Forces 17 181 18 [1,3,17,15,16,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166736 : Forces 17 181 18 [1,3,0,15,16,9,12,17,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166737 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step166738 : Forces 17 181 18 [1,3,0,15,16,9,12,0,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 37 ?_
  decide +kernel

theorem step143989 : Forces 17 181 17 [1,3,0,15,16,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166736⟩, True.intro⟩, step166737⟩, True.intro⟩, True.intro⟩, step166738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166739 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166740 : Forces 17 181 18 [1,3,17,15,0,9,12,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166741 : Forces 17 181 18 [1,3,0,15,17,9,12,16,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step175611 : Forces 17 181 19 [1,3,0,15,0,9,12,16,10,17,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175612 : Forces 17 181 19 [1,3,18,15,0,9,12,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175613 : Forces 17 181 19 [1,3,0,15,18,9,12,16,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175614 : Forces 17 181 19 [1,3,0,15,0,9,12,16,10,17,8,14,18,6,5,2] [] Required := by
  refine collision 7 10 11 15 43 ?_
  decide +kernel

theorem step166742 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,17,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175612⟩, True.intro⟩, step175613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166743 : Forces 17 181 18 [1,3,0,15,0,9,12,16,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143990 : Forces 17 181 17 [1,3,0,15,0,9,12,16,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166740⟩, True.intro⟩, step166741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166742⟩, True.intro⟩, True.intro⟩, step166743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166744 : Forces 17 181 18 [1,3,0,15,0,9,12,0,10,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166745 : Forces 17 181 18 [1,3,17,15,0,9,12,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166746 : Forces 17 181 18 [1,3,0,15,17,9,12,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step166747 : Forces 17 181 18 [1,3,0,15,0,9,12,17,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step166748 : Forces 17 181 18 [1,3,0,15,0,9,12,0,10,16,8,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step143991 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166745⟩, True.intro⟩, step166746⟩, True.intro⟩, True.intro⟩, step166747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143992 : Forces 17 181 17 [1,3,0,15,0,9,12,0,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113618 : Forces 17 181 16 [1,3,0,15,0,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143988⟩, True.intro⟩, step143989⟩, True.intro⟩, True.intro⟩, step143990⟩, True.intro⟩, step143991⟩, True.intro⟩, True.intro⟩, step143992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113619 : Forces 17 181 16 [1,3,0,0,15,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac20d5a13549325a0e2d061282913c718838c2),(1,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(5,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(4,p 0x6b5a2d4a1084091c318818c2)] ?_
  decide +kernel

theorem step143993 : Forces 17 181 17 [1,3,0,0,0,9,12,15,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step143994 : Forces 17 181 17 [1,3,16,0,0,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a162108)] ?_
  decide +kernel

theorem step166749 : Forces 17 181 18 [1,3,0,16,0,9,12,15,10,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166750 : Forces 17 181 18 [1,3,17,16,0,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 37 ?_
  decide +kernel

theorem step166751 : Forces 17 181 18 [1,3,0,16,17,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166752 : Forces 17 181 18 [1,3,0,16,0,9,12,15,10,17,8,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step166753 : Forces 17 181 18 [1,3,0,16,0,9,12,15,10,0,8,14,17,6,5,2] [] Required := by
  refine collision 6 9 11 14 37 ?_
  decide +kernel

theorem step143995 : Forces 17 181 17 [1,3,0,16,0,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166750⟩, True.intro⟩, step166751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166752⟩, True.intro⟩, True.intro⟩, step166753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143996 : Forces 17 181 17 [1,3,0,0,16,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step143997 : Forces 17 181 17 [1,3,0,0,0,9,12,15,10,16,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a86b524d13c618830c2),(527,p 0x6b5a3491c318818c2),(526,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step143998 : Forces 17 181 17 [1,3,0,0,0,9,12,15,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113620 : Forces 17 181 16 [1,3,0,0,0,9,12,15,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143994⟩, step143995⟩, step143996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143997⟩, True.intro⟩, True.intro⟩, step143998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113621 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,15,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464b41c520c4cf34618830c2),(666,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step113622 : Forces 17 181 16 [1,3,0,0,0,9,12,0,10,0,8,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90360 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113617⟩, step113618⟩, step113619⟩, True.intro⟩, True.intro⟩, step113620⟩, True.intro⟩, step113621⟩, True.intro⟩, True.intro⟩, step113622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90361 : Forces 17 181 15 [1,3,0,0,0,9,12,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71673 : Forces 17 181 14 [1,3,0,0,0,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90355⟩, step90356⟩, step90357⟩, True.intro⟩, True.intro⟩, step90358⟩, True.intro⟩, step90359⟩, True.intro⟩, step90360⟩, step90361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53589 : Forces 17 181 13 [1,3,0,0,0,9,12,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71673
  decide +kernel

theorem step90362 : Forces 17 181 15 [1,3,0,0,0,9,0,12,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629231482e51cc4cf34618830c2),(4,p 0x861418b3662922d482e51cc44f34618830c2),(12,p 0x861398b3662922d482a49cc44f34518828c2),(8,p 0x85b318b325a9229482641cc3cb24418820c2),(4,p 0x36c98c59729492239cc3491c318818c2),(2,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step90363 : Forces 17 181 15 [1,3,14,0,0,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052941ce7162108)] ?_
  decide +kernel

theorem step113623 : Forces 17 181 16 [1,3,0,14,0,9,0,12,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step113624 : Forces 17 181 16 [1,3,15,14,0,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step113625 : Forces 17 181 16 [1,3,0,14,15,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(486,p 0x2185062cd98a48c520b94730939439c834618830c2),(139,p 0x2185062cc98a48b520a92730839439c834618830c2),(347,p 0x10b6631664b52452904c839839ca24418820c2),(70,p 0x859318b2e5a9229482239cc24418820c2)] ?_
  decide +kernel

theorem step143999 : Forces 17 181 17 [1,3,0,14,0,9,15,12,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144000 : Forces 17 181 17 [1,3,16,14,0,9,15,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step144001 : Forces 17 181 17 [1,3,0,14,16,9,15,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step144002 : Forces 17 181 17 [1,3,0,14,0,9,15,12,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144003 : Forces 17 181 17 [1,3,0,14,0,9,15,12,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144004 : Forces 17 181 17 [1,3,0,14,0,9,15,12,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113626 : Forces 17 181 16 [1,3,0,14,0,9,15,12,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144000⟩, True.intro⟩, step144001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144002⟩, True.intro⟩, step144003⟩, step144004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113627 : Forces 17 181 16 [1,3,0,14,0,9,0,12,10,15,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step144005 : Forces 17 181 17 [1,3,0,14,0,9,0,12,10,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step144006 : Forces 17 181 17 [1,3,16,14,0,9,0,12,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a50739c294a)] ?_
  decide +kernel

theorem step144007 : Forces 17 181 17 [1,3,0,14,16,9,0,12,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step166754 : Forces 17 181 18 [1,3,0,14,0,9,16,12,10,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step175615 : Forces 17 181 19 [1,3,17,14,0,9,16,12,10,0,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step175616 : Forces 17 181 19 [1,3,17,14,18,9,16,12,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c)] ?_
  decide +kernel

theorem step175617 : Forces 17 181 19 [1,3,17,14,0,9,16,12,10,18,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 28 ?_
  decide +kernel

theorem step175618 : Forces 17 181 19 [1,3,17,14,0,9,16,12,10,0,8,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step166755 : Forces 17 181 18 [1,3,17,14,0,9,16,12,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175617⟩, True.intro⟩, True.intro⟩, step175618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166756 : Forces 17 181 18 [1,3,0,14,17,9,16,12,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166757 : Forces 17 181 18 [1,3,0,14,0,9,16,12,10,17,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166758 : Forces 17 181 18 [1,3,0,14,0,9,16,12,10,0,8,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step144008 : Forces 17 181 17 [1,3,0,14,0,9,16,12,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166755⟩, True.intro⟩, step166756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166757⟩, True.intro⟩, True.intro⟩, step166758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144009 : Forces 17 181 17 [1,3,0,14,0,9,0,12,10,16,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab1ad51728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step144010 : Forces 17 181 17 [1,3,0,14,0,9,0,12,10,0,8,15,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step113628 : Forces 17 181 16 [1,3,0,14,0,9,0,12,10,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144006⟩, True.intro⟩, step144007⟩, True.intro⟩, step144008⟩, True.intro⟩, True.intro⟩, step144009⟩, True.intro⟩, True.intro⟩, step144010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113629 : Forces 17 181 16 [1,3,0,14,0,9,0,12,10,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b314916a41728e622394834618830c2),(666,p 0x19318b2e5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step90364 : Forces 17 181 15 [1,3,0,14,0,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113624⟩, True.intro⟩, step113625⟩, True.intro⟩, step113626⟩, True.intro⟩, True.intro⟩, step113627⟩, True.intro⟩, step113628⟩, step113629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90365 : Forces 17 181 15 [1,3,0,0,14,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x430a0c59b314918a41728e612728f34618830c2),(215,p 0x42d98c5972d4914a41320e60e728d24418820c2),(215,p 0x3a63182d4a0e73891c318818c2),(108,p 0x366318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step113630 : Forces 17 181 16 [1,3,0,0,0,9,14,12,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step113631 : Forces 17 181 16 [1,3,15,0,0,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step144011 : Forces 17 181 17 [1,3,0,15,0,9,14,12,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144012 : Forces 17 181 17 [1,3,16,15,0,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step144013 : Forces 17 181 17 [1,3,0,15,16,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0c59b314918a40b51c528c34618830c2),(322,p 0x430a0c59b314916a40b51c528c34618830c2),(323,p 0x10b6631664b524529024418820c2)] ?_
  decide +kernel

theorem step144014 : Forces 17 181 17 [1,3,0,15,0,9,14,12,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step166759 : Forces 17 181 18 [1,3,0,15,0,9,14,12,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166760 : Forces 17 181 18 [1,3,17,15,0,9,14,12,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step166761 : Forces 17 181 18 [1,3,0,15,17,9,14,12,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step166762 : Forces 17 181 18 [1,3,0,15,0,9,14,12,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step166763 : Forces 17 181 18 [1,3,0,15,0,9,14,12,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144015 : Forces 17 181 17 [1,3,0,15,0,9,14,12,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166760⟩, True.intro⟩, step166761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166762⟩, True.intro⟩, True.intro⟩, step166763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144016 : Forces 17 181 17 [1,3,0,15,0,9,14,12,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step113632 : Forces 17 181 16 [1,3,0,15,0,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144012⟩, True.intro⟩, step144013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144014⟩, True.intro⟩, step144015⟩, step144016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113633 : Forces 17 181 16 [1,3,0,0,15,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(222,p 0x42d98c5992d4914a40b24418820c2),(222,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step113634 : Forces 17 181 16 [1,3,0,0,0,9,14,12,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113635 : Forces 17 181 16 [1,3,0,0,0,9,14,12,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113636 : Forces 17 181 16 [1,3,0,0,0,9,14,12,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90366 : Forces 17 181 15 [1,3,0,0,0,9,14,12,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113631⟩, step113632⟩, step113633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113634⟩, True.intro⟩, step113635⟩, step113636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90367 : Forces 17 181 15 [1,3,0,0,0,9,0,12,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step90368 : Forces 17 181 15 [1,3,0,0,0,9,0,12,10,0,8,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step90369 : Forces 17 181 15 [1,3,0,0,0,9,0,12,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b3662922d482e51cc44f34618830c2),(666,p 0xc98c59729492239cc3491c318818c2)] ?_
  decide +kernel

theorem step71674 : Forces 17 181 14 [1,3,0,0,0,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90363⟩, step90364⟩, step90365⟩, True.intro⟩, step90366⟩, True.intro⟩, True.intro⟩, step90367⟩, True.intro⟩, step90368⟩, step90369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53590 : Forces 17 181 13 [1,3,0,0,0,9,0,12,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71674
  decide +kernel

end Pure17L181
