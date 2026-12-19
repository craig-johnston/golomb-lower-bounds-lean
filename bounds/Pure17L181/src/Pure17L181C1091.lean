import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90306 : Forces 17 181 15 [1,3,0,0,0,9,10,12,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49c524c4cf34618830c2),(4,p 0x861418b36c96940b49c524c44f34618830c2),(12,p 0x861398b36c96940a49c4a4c44f34518828c2),(8,p 0x42d98c5995ca4a04a4e3cb24418820c2),(4,p 0x6d9318b2e52523491c318818c2),(2,p 0x1b318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step90307 : Forces 17 181 15 [1,3,14,0,0,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6152529162108)] ?_
  decide +kernel

theorem step113483 : Forces 17 181 16 [1,3,0,14,0,9,10,12,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113484 : Forces 17 181 16 [1,3,15,14,0,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step113485 : Forces 17 181 16 [1,3,0,14,15,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c283166d9312816938a4984a4a34618830c2),(455,p 0x861418b36c96940b49c524c34618830c2),(227,p 0x42d98c5995ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step143819 : Forces 17 181 17 [1,3,0,14,0,9,10,12,15,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143820 : Forces 17 181 17 [1,3,16,14,0,9,10,12,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step143821 : Forces 17 181 17 [1,3,0,14,16,9,10,12,15,0,8,0,0,6,5,2] [] Required := by
  refine priced 10007 [(50,p 0x430a0c5a1354918a40b51c5a8c3c718838c2),(214,p 0x430a0c59b314918a40b51c528c3c618830c2),(66,p 0x430a0c59b314918a40b51c528c34618830c2),(124,p 0x2185062cd98a48b5205a8e34618830c2),(157,p 0x2185062cd98a48b5205a8e34518828c2),(33,p 0x10b66b1664b5245a902c518828c2),(297,p 0x10b6631664b524529024418820c2),(181,p 0x6cc6305a941c318818c2)] ?_
  decide +kernel

theorem step143822 : Forces 17 181 17 [1,3,0,14,0,9,10,12,15,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 10 31 ?_
  decide +kernel

theorem step166589 : Forces 17 181 18 [1,3,0,14,0,9,10,12,15,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166590 : Forces 17 181 18 [1,3,17,14,0,9,10,12,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 31 ?_
  decide +kernel

theorem step166591 : Forces 17 181 18 [1,3,0,14,17,9,10,12,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 31 ?_
  decide +kernel

theorem step166592 : Forces 17 181 18 [1,3,0,14,0,9,10,12,15,17,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x8506b0835639aa26414834618830c2),(267,p 0x42735835ab1e314824418820c2),(667,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step166593 : Forces 17 181 18 [1,3,0,14,0,9,10,12,15,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step143823 : Forces 17 181 17 [1,3,0,14,0,9,10,12,15,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166590⟩, True.intro⟩, step166591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166592⟩, True.intro⟩, True.intro⟩, step166593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143824 : Forces 17 181 17 [1,3,0,14,0,9,10,12,15,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113486 : Forces 17 181 16 [1,3,0,14,0,9,10,12,15,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143820⟩, True.intro⟩, step143821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143822⟩, True.intro⟩, step143823⟩, step143824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113487 : Forces 17 181 16 [1,3,0,14,0,9,10,12,0,15,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a05a4e292626414834618830c2),(416,p 0x10ba6316318a2e525025271e314824418820c2),(278,p 0x10b66316318a2e4a5025271e314824418820c2),(278,p 0x36c98c5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step113488 : Forces 17 181 16 [1,3,0,14,0,9,10,12,0,0,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(500,p 0x2141ac20d59d64c4a05a4e292626414834618830c2),(167,p 0x2141ac20d59b64b4a0524e25262239482c518828c2),(500,p 0x6b5a5c94a4294a1c318818c2),(333,p 0x6b5a5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113489 : Forces 17 181 16 [1,3,0,14,0,9,10,12,0,0,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109ec5995cb4a0524e25262239482c518828c2),(834,p 0x3263165ca4a4314a1c318818c2)] ?_
  decide +kernel

theorem step90308 : Forces 17 181 15 [1,3,0,14,0,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113484⟩, True.intro⟩, step113485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113486⟩, step113487⟩, True.intro⟩, step113488⟩, step113489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90309 : Forces 17 181 15 [1,3,0,0,14,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0c59d64b4a05a4e29261292913c618830c2),(1,p 0x759318b2e99294091c318818c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step90310 : Forces 17 181 15 [1,3,0,0,0,9,10,12,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x430a0c59d314918a40b51c5a8c4d134618830c2),(74,p 0x430a0c59b314916a40b51c528c4d134618830c2),(223,p 0x10ba6b1664b52452903cd24418820c2),(74,p 0x85b318b2e5a923cb24418820c2),(963,p 0x1d64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step90311 : Forces 17 181 15 [1,3,0,0,0,9,10,12,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90312 : Forces 17 181 15 [1,3,0,0,0,9,10,12,0,0,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step90313 : Forces 17 181 15 [1,3,0,0,0,9,10,12,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21418b36c96940b49c524c44f34618830c2),(666,p 0x19318b2e52523491c318818c2)] ?_
  decide +kernel

theorem step71667 : Forces 17 181 14 [1,3,0,0,0,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90307⟩, step90308⟩, step90309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90310⟩, step90311⟩, True.intro⟩, step90312⟩, step90313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53571 : Forces 17 181 13 [1,3,0,0,0,9,10,12,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71667
  decide +kernel

theorem step90314 : Forces 17 181 15 [1,3,0,0,0,9,10,0,12,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step90315 : Forces 17 181 15 [1,3,14,0,0,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step113490 : Forces 17 181 16 [1,3,0,14,0,9,10,0,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113491 : Forces 17 181 16 [1,3,15,14,0,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step113492 : Forces 17 181 16 [1,3,0,14,15,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x2185062ce98a4992d0716830941442083c718838c2),(445,p 0x10c283166cc524b96838a418420a34618830c2),(222,p 0x85b318b325a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step143825 : Forces 17 181 17 [1,3,0,14,0,9,10,15,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143826 : Forces 17 181 17 [1,3,16,14,0,9,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step143827 : Forces 17 181 17 [1,3,0,14,16,9,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step166594 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166595 : Forces 17 181 18 [1,3,17,14,0,9,10,15,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step166596 : Forces 17 181 18 [1,3,0,14,17,9,10,15,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step166597 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,16,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step166598 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,16,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143828 : Forces 17 181 17 [1,3,0,14,0,9,10,15,12,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166595⟩, True.intro⟩, step166596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166597⟩, step166598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166599 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166600 : Forces 17 181 18 [1,3,17,14,0,9,10,15,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step166601 : Forces 17 181 18 [1,3,0,14,17,9,10,15,12,0,8,16,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166602 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,17,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166603 : Forces 17 181 18 [1,3,0,14,0,9,10,15,12,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step143829 : Forces 17 181 17 [1,3,0,14,0,9,10,15,12,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166600⟩, True.intro⟩, step166601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166602⟩, True.intro⟩, True.intro⟩, step166603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143830 : Forces 17 181 17 [1,3,0,14,0,9,10,15,12,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113493 : Forces 17 181 16 [1,3,0,14,0,9,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143826⟩, True.intro⟩, step143827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143828⟩, True.intro⟩, step143829⟩, step143830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143831 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143832 : Forces 17 181 17 [1,3,16,14,0,9,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step143833 : Forces 17 181 17 [1,3,0,14,16,9,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step143834 : Forces 17 181 17 [1,3,0,14,0,9,10,16,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step166604 : Forces 17 181 18 [1,3,0,14,0,9,10,0,12,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166605 : Forces 17 181 18 [1,3,17,14,0,9,10,0,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step166606 : Forces 17 181 18 [1,3,0,14,17,9,10,0,12,15,8,16,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0716830941442083c718838c2),(588,p 0x842018c6),(589,p 0x18c6)] ?_
  decide +kernel

theorem step166607 : Forces 17 181 18 [1,3,0,14,0,9,10,17,12,15,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step166608 : Forces 17 181 18 [1,3,0,14,0,9,10,0,12,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step143835 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166605⟩, True.intro⟩, step166606⟩, True.intro⟩, True.intro⟩, step166607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143836 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,15,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step113494 : Forces 17 181 16 [1,3,0,14,0,9,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143832⟩, True.intro⟩, step143833⟩, True.intro⟩, True.intro⟩, step143834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143835⟩, step143836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143837 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143838 : Forces 17 181 17 [1,3,16,14,0,9,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step143839 : Forces 17 181 17 [1,3,0,14,16,9,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 38 [(2,p 0x10a0d6106acd98a4972d0714830941442083c618830c2),(1,p 0x8506b0835664c524b948389418420a34618830c2)] ?_
  decide +kernel

theorem step166609 : Forces 17 181 18 [1,3,0,14,0,9,10,16,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166610 : Forces 17 181 18 [1,3,17,14,0,9,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step166611 : Forces 17 181 18 [1,3,0,14,17,9,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step175567 : Forces 17 181 19 [1,3,0,14,0,9,10,16,12,17,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175568 : Forces 17 181 19 [1,3,18,14,0,9,10,16,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step175569 : Forces 17 181 19 [1,3,0,14,18,9,10,16,12,17,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step175570 : Forces 17 181 19 [1,3,0,14,0,9,10,16,12,17,8,15,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step166612 : Forces 17 181 18 [1,3,0,14,0,9,10,16,12,17,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175568⟩, True.intro⟩, step175569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166613 : Forces 17 181 18 [1,3,0,14,0,9,10,16,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143840 : Forces 17 181 17 [1,3,0,14,0,9,10,16,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166610⟩, True.intro⟩, step166611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166612⟩, True.intro⟩, True.intro⟩, step166613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166614 : Forces 17 181 18 [1,3,0,14,0,9,10,0,12,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166615 : Forces 17 181 18 [1,3,17,14,0,9,10,0,12,16,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step166616 : Forces 17 181 18 [1,3,0,14,17,9,10,0,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step166617 : Forces 17 181 18 [1,3,0,14,0,9,10,17,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step166618 : Forces 17 181 18 [1,3,0,14,0,9,10,0,12,16,8,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143841 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166615⟩, True.intro⟩, step166616⟩, True.intro⟩, True.intro⟩, step166617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143842 : Forces 17 181 17 [1,3,0,14,0,9,10,0,12,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113495 : Forces 17 181 16 [1,3,0,14,0,9,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143838⟩, True.intro⟩, step143839⟩, True.intro⟩, True.intro⟩, step143840⟩, True.intro⟩, step143841⟩, True.intro⟩, True.intro⟩, step143842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113496 : Forces 17 181 16 [1,3,0,14,0,9,10,0,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 9996 [(72,p 0x10a0c5a13549325a0e2d0626414834618830c2),(435,p 0x10a0c59b31492e5a0e290622394834618830c2),(181,p 0x109cc5992d492a4a0e25061e314824418820c2),(471,p 0xd98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90316 : Forces 17 181 15 [1,3,0,14,0,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113491⟩, True.intro⟩, step113492⟩, True.intro⟩, True.intro⟩, step113493⟩, True.intro⟩, step113494⟩, True.intro⟩, step113495⟩, step113496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113497 : Forces 17 181 16 [1,3,0,0,14,9,10,0,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step113498 : Forces 17 181 16 [1,3,15,0,14,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step113499 : Forces 17 181 16 [1,3,0,15,14,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x2185062ce98a4992d0716830941442083c718838c2),(445,p 0x10c283166cc524b96838a418420a34618830c2),(222,p 0x85b318b325a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step113500 : Forces 17 181 16 [1,3,0,0,14,9,10,15,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(222,p 0x42d98c5992d4914a40b24418820c2),(222,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step113501 : Forces 17 181 16 [1,3,0,0,14,9,10,0,12,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step113502 : Forces 17 181 16 [1,3,0,0,14,9,10,0,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step113503 : Forces 17 181 16 [1,3,0,0,14,9,10,0,12,0,8,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c59b31492e5a0e290610828f34618830c2),(666,p 0x3263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step90317 : Forces 17 181 15 [1,3,0,0,14,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113498⟩, step113499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113500⟩, True.intro⟩, step113501⟩, True.intro⟩, step113502⟩, step113503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113504 : Forces 17 181 16 [1,3,0,0,0,9,10,14,12,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(4,p 0x430a0c59b314916a40b51c528c44f34618830c2),(12,p 0x2184e62cd98a48b520528e44f34518828c2),(8,p 0x10b6631664b52452903cb24418820c2),(4,p 0x6d9318b2e52923491c318818c2),(2,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step113505 : Forces 17 181 16 [1,3,15,0,0,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step143843 : Forces 17 181 17 [1,3,0,15,0,9,10,14,12,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step143844 : Forces 17 181 17 [1,3,16,15,0,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step143845 : Forces 17 181 17 [1,3,0,15,16,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x430a0c59b314916a40b51c528c34618830c2),(222,p 0x10b6631664b524529024418820c2),(222,p 0x6d9318b2e52921c318818c2)] ?_
  decide +kernel

theorem step143846 : Forces 17 181 17 [1,3,0,15,0,9,10,14,12,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143847 : Forces 17 181 17 [1,3,0,15,0,9,10,14,12,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step143848 : Forces 17 181 17 [1,3,0,15,0,9,10,14,12,0,8,0,16,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x85062cd98a48b5205a8e294622394834618830c2),(666,p 0x3263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step113506 : Forces 17 181 16 [1,3,0,15,0,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143844⟩, True.intro⟩, step143845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143846⟩, True.intro⟩, step143847⟩, step143848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113507 : Forces 17 181 16 [1,3,0,0,15,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step113508 : Forces 17 181 16 [1,3,0,0,0,9,10,14,12,15,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step143849 : Forces 17 181 17 [1,3,0,0,0,9,10,14,12,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step143850 : Forces 17 181 17 [1,3,16,0,0,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step166619 : Forces 17 181 18 [1,3,0,16,0,9,10,14,12,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166620 : Forces 17 181 18 [1,3,17,16,0,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 6 9 36 ?_
  decide +kernel

theorem step166621 : Forces 17 181 18 [1,3,0,16,17,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step166622 : Forces 17 181 18 [1,3,0,16,0,9,10,14,12,17,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x8506b0835639aa26414834618830c2),(267,p 0x42735835ab1e314824418820c2),(667,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step166623 : Forces 17 181 18 [1,3,0,16,0,9,10,14,12,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step143851 : Forces 17 181 17 [1,3,0,16,0,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166620⟩, True.intro⟩, step166621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166622⟩, True.intro⟩, True.intro⟩, step166623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143852 : Forces 17 181 17 [1,3,0,0,16,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566cc52462902d4714a30f34618830c2),(370,p 0x35ad14a5091c318818c2)] ?_
  decide +kernel

theorem step143853 : Forces 17 181 17 [1,3,0,0,0,9,10,14,12,16,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143854 : Forces 17 181 17 [1,3,0,0,0,9,10,14,12,0,8,15,16,6,5,2] [] Required := by
  refine collision 5 9 10 14 45 ?_
  decide +kernel

theorem step113509 : Forces 17 181 16 [1,3,0,0,0,9,10,14,12,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step143849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143850⟩, step143851⟩, step143852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143853⟩, True.intro⟩, True.intro⟩, step143854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113510 : Forces 17 181 16 [1,3,0,0,0,9,10,14,12,0,8,0,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90318 : Forces 17 181 15 [1,3,0,0,0,9,10,14,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113505⟩, step113506⟩, step113507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113508⟩, True.intro⟩, step113509⟩, step113510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113511 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step113512 : Forces 17 181 16 [1,3,15,0,0,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step143855 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step143856 : Forces 17 181 17 [1,3,16,15,0,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step143857 : Forces 17 181 17 [1,3,0,15,16,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10c28316418a1ac4992d0716830941442083c718838c2),(416,p 0x216cc62c631454941c420c24418820c2),(139,p 0x216cc62c63144c941c420c24418820c2),(139,p 0x1b64c62c42101c318818c2)] ?_
  decide +kernel

theorem step143858 : Forces 17 181 17 [1,3,0,15,0,9,10,16,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step166624 : Forces 17 181 18 [1,3,0,15,0,9,10,0,12,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166625 : Forces 17 181 18 [1,3,17,15,0,9,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step166626 : Forces 17 181 18 [1,3,0,15,17,9,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step175571 : Forces 17 181 19 [1,3,0,15,0,9,10,17,12,14,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175572 : Forces 17 181 19 [1,3,18,15,0,9,10,17,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175573 : Forces 17 181 19 [1,3,0,15,18,9,10,17,12,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step175574 : Forces 17 181 19 [1,3,0,15,0,9,10,17,12,14,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166627 : Forces 17 181 18 [1,3,0,15,0,9,10,17,12,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175572⟩, True.intro⟩, step175573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166628 : Forces 17 181 18 [1,3,0,15,0,9,10,0,12,14,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step143859 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166625⟩, True.intro⟩, step166626⟩, True.intro⟩, True.intro⟩, step166627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143860 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113513 : Forces 17 181 16 [1,3,0,15,0,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step143855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143856⟩, True.intro⟩, step143857⟩, True.intro⟩, True.intro⟩, step143858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143859⟩, step143860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113514 : Forces 17 181 16 [1,3,0,0,15,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step113515 : Forces 17 181 16 [1,3,0,0,0,9,10,15,12,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step113516 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,14,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(476,p 0x39ad26420e3491c318818c2),(477,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step113517 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,14,8,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step90319 : Forces 17 181 15 [1,3,0,0,0,9,10,0,12,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113512⟩, step113513⟩, step113514⟩, True.intro⟩, True.intro⟩, step113515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113516⟩, step113517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113518 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step113519 : Forces 17 181 16 [1,3,15,0,0,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step143861 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step143862 : Forces 17 181 17 [1,3,16,15,0,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step143863 : Forces 17 181 17 [1,3,0,15,16,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step166629 : Forces 17 181 18 [1,3,0,15,0,9,10,16,12,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166630 : Forces 17 181 18 [1,3,17,15,0,9,10,16,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step166631 : Forces 17 181 18 [1,3,0,15,17,9,10,16,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step175575 : Forces 17 181 19 [1,3,0,15,0,9,10,16,12,17,8,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175576 : Forces 17 181 19 [1,3,18,15,0,9,10,16,12,17,8,14,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step175577 : Forces 17 181 19 [1,3,0,15,18,9,10,16,12,17,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step175578 : Forces 17 181 19 [1,3,0,15,0,9,10,16,12,17,8,14,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step166632 : Forces 17 181 18 [1,3,0,15,0,9,10,16,12,17,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175576⟩, True.intro⟩, step175577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166633 : Forces 17 181 18 [1,3,0,15,0,9,10,16,12,0,8,14,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143864 : Forces 17 181 17 [1,3,0,15,0,9,10,16,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166630⟩, True.intro⟩, step166631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166632⟩, True.intro⟩, True.intro⟩, step166633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166634 : Forces 17 181 18 [1,3,0,15,0,9,10,0,12,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166635 : Forces 17 181 18 [1,3,17,15,0,9,10,0,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step166636 : Forces 17 181 18 [1,3,0,15,17,9,10,0,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step166637 : Forces 17 181 18 [1,3,0,15,0,9,10,17,12,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step166638 : Forces 17 181 18 [1,3,0,15,0,9,10,0,12,16,8,14,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step143865 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166635⟩, True.intro⟩, step166636⟩, True.intro⟩, True.intro⟩, step166637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143866 : Forces 17 181 17 [1,3,0,15,0,9,10,0,12,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113520 : Forces 17 181 16 [1,3,0,15,0,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143862⟩, True.intro⟩, step143863⟩, True.intro⟩, True.intro⟩, step143864⟩, True.intro⟩, step143865⟩, True.intro⟩, True.intro⟩, step143866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113521 : Forces 17 181 16 [1,3,0,0,15,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x2141ac20d5a13549325a0e2d061282913c718838c2),(1,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(5,p 0x2141ac20d59b31492e5a0e290612828f34618830c2),(4,p 0x6b5a2d4a1084091c318818c2)] ?_
  decide +kernel

theorem step143867 : Forces 17 181 17 [1,3,0,0,0,9,10,15,12,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(4,p 0x2141ac20d59b314916a40b51c528c44f34618830c2),(12,p 0x10a0d60e6acd98a48b520528e44f34518828c2),(8,p 0x426b5864b52452903cb24418820c2),(4,p 0x35ad2e52923491c318818c2),(2,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step143868 : Forces 17 181 17 [1,3,16,0,0,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step166639 : Forces 17 181 18 [1,3,0,16,0,9,10,15,12,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166640 : Forces 17 181 18 [1,3,17,16,0,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 37 ?_
  decide +kernel

theorem step166641 : Forces 17 181 18 [1,3,0,16,17,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step166642 : Forces 17 181 18 [1,3,0,16,0,9,10,15,12,17,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166643 : Forces 17 181 18 [1,3,0,16,0,9,10,15,12,0,8,14,17,6,5,2] [] Required := by
  refine collision 6 9 11 14 37 ?_
  decide +kernel

theorem step143869 : Forces 17 181 17 [1,3,0,16,0,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166640⟩, True.intro⟩, step166641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166642⟩, True.intro⟩, True.intro⟩, step166643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143870 : Forces 17 181 17 [1,3,0,0,16,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step143871 : Forces 17 181 17 [1,3,0,0,0,9,10,15,12,16,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a86b524d13c618830c2),(527,p 0x6b5a3491c318818c2),(526,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step143872 : Forces 17 181 17 [1,3,0,0,0,9,10,15,12,0,8,14,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113522 : Forces 17 181 16 [1,3,0,0,0,9,10,15,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step143867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143868⟩, step143869⟩, step143870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143871⟩, True.intro⟩, True.intro⟩, step143872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113523 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,15,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(769,p 0xd6b442102c91c318818c2),(513,p 0x84202108)] ?_
  decide +kernel

theorem step113524 : Forces 17 181 16 [1,3,0,0,0,9,10,0,12,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step90320 : Forces 17 181 15 [1,3,0,0,0,9,10,0,12,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113519⟩, step113520⟩, step113521⟩, True.intro⟩, True.intro⟩, step113522⟩, True.intro⟩, step113523⟩, True.intro⟩, True.intro⟩, step113524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90321 : Forces 17 181 15 [1,3,0,0,0,9,10,0,12,0,8,0,14,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x21398b325a9254941c4a0c3cd24418820c2),(1333,p 0xc98c597294926420e3491c318818c2),(667,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step71668 : Forces 17 181 14 [1,3,0,0,0,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90315⟩, step90316⟩, step90317⟩, True.intro⟩, True.intro⟩, step90318⟩, True.intro⟩, step90319⟩, True.intro⟩, step90320⟩, step90321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53572 : Forces 17 181 13 [1,3,0,0,0,9,10,0,12,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71668
  decide +kernel

theorem step53573 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(217,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(218,p 0x861418b20c51b64b41c5a0c4d13c618830c2),(435,p 0x85b318b18c51754941c420c3cd24418820c2),(434,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step53574 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b083566d95ca41c4a0c44f2c518828c2),(370,p 0xd6b4aa642102c91c318818c2),(2222,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step53575 : Forces 17 181 13 [1,3,0,0,0,9,10,0,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x4283166d95cb41c520c44f34618830c2),(666,p 0x19318b2eaa2420e3491c318818c2)] ?_
  decide +kernel

end Pure17L181
