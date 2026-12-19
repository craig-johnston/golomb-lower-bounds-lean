import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87650 : Forces 17 181 15 [1,3,0,12,0,8,0,0,9,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629265728e626394834618830c2),(4,p 0x861418b3662925d728e622394834618830c2),(12,p 0x861398b3662925d524e622394834518828c2),(8,p 0x85b318b325a9255320e61e294824418820c2),(4,p 0x1b64c62cb94a491447398314a1c318818c2),(2,p 0x6cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step87651 : Forces 17 181 15 [1,3,14,12,0,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529444739c294a)] ?_
  decide +kernel

theorem step87652 : Forces 17 181 15 [1,3,0,12,14,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x430a0c59b314932b94730939439c834618830c2),(371,p 0x430a0c59b31492eb94730839439c834618830c2),(185,p 0x4309cc59931492ea92730839439c834618830c2),(185,p 0x216cc62cc96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step107925 : Forces 17 181 16 [1,3,0,12,0,8,14,0,9,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107926 : Forces 17 181 16 [1,3,15,12,0,8,14,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step107927 : Forces 17 181 16 [1,3,0,12,15,8,14,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x10c283166cc524c96838a4184a0a34618830c2),(371,p 0x10c283166cc524b96838a418420a34618830c2),(185,p 0x10c2731664c524b948389418420a34618830c2),(185,p 0x85b318b325a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step135977 : Forces 17 181 17 [1,3,0,12,0,8,14,15,9,0,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step135978 : Forces 17 181 17 [1,3,16,12,0,8,14,15,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x861418b3262922d4814a3911ca40c51862883142),(870,p 0x42d98c5972d491a2948),(1522,p 0x3ac98c59729491a2948)] ?_
  decide +kernel

theorem step135979 : Forces 17 181 17 [1,3,0,12,16,8,14,15,9,0,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step135980 : Forces 17 181 17 [1,3,0,12,0,8,14,15,9,16,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(111,p 0x10be6b16318a1e314824418820c2),(889,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step160309 : Forces 17 181 18 [1,3,0,12,0,8,14,15,9,0,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160310 : Forces 17 181 18 [1,3,17,12,0,8,14,15,9,0,10,16,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 29 ?_
  decide +kernel

theorem step160311 : Forces 17 181 18 [1,3,0,12,17,8,14,15,9,0,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step160312 : Forces 17 181 18 [1,3,0,12,0,8,14,15,9,17,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step160313 : Forces 17 181 18 [1,3,0,12,0,8,14,15,9,0,10,16,17,6,5,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step135981 : Forces 17 181 17 [1,3,0,12,0,8,14,15,9,0,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160310⟩, True.intro⟩, step160311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160312⟩, True.intro⟩, True.intro⟩, step160313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135982 : Forces 17 181 17 [1,3,0,12,0,8,14,15,9,0,10,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step107928 : Forces 17 181 16 [1,3,0,12,0,8,14,15,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135978⟩, True.intro⟩, step135979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135980⟩, True.intro⟩, step135981⟩, step135982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135983 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step135984 : Forces 17 181 17 [1,3,16,12,0,8,14,0,9,15,10,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071a3148)] ?_
  decide +kernel

theorem step135985 : Forces 17 181 17 [1,3,0,12,16,8,14,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135986 : Forces 17 181 17 [1,3,0,12,0,8,14,16,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step160314 : Forces 17 181 18 [1,3,0,12,0,8,14,0,9,15,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160315 : Forces 17 181 18 [1,3,17,12,0,8,14,0,9,15,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x20d69321071a2948),(1666,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step160316 : Forces 17 181 18 [1,3,0,12,17,8,14,0,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160317 : Forces 17 181 18 [1,3,0,12,0,8,14,17,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160318 : Forces 17 181 18 [1,3,0,12,0,8,14,0,9,15,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step135987 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160315⟩, True.intro⟩, step160316⟩, True.intro⟩, True.intro⟩, step160317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135988 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,15,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step107929 : Forces 17 181 16 [1,3,0,12,0,8,14,0,9,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135984⟩, True.intro⟩, step135985⟩, True.intro⟩, True.intro⟩, step135986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135987⟩, step135988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135989 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step135990 : Forces 17 181 17 [1,3,16,12,0,8,14,0,9,0,10,15,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0xf6b4b94a49321071a2948)] ?_
  decide +kernel

theorem step135991 : Forces 17 181 17 [1,3,0,12,16,8,14,0,9,0,10,15,0,6,5,2] [] Required := by
  refine priced 9998 [(278,p 0x8506b083566cc524c96838a4184a0a34618830c2),(278,p 0x8506b083566cc524b96838a418420a34618830c2),(277,p 0x8506b0735664c524b948389418420a34618830c2)] ?_
  decide +kernel

theorem step135992 : Forces 17 181 17 [1,3,0,12,0,8,14,16,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step135993 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,16,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step135994 : Forces 17 181 17 [1,3,0,12,0,8,14,0,9,0,10,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step107930 : Forces 17 181 16 [1,3,0,12,0,8,14,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135990⟩, True.intro⟩, step135991⟩, True.intro⟩, True.intro⟩, step135992⟩, True.intro⟩, step135993⟩, True.intro⟩, True.intro⟩, step135994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107931 : Forces 17 181 16 [1,3,0,12,0,8,14,0,9,0,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step87653 : Forces 17 181 15 [1,3,0,12,0,8,14,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107926⟩, True.intro⟩, step107927⟩, True.intro⟩, True.intro⟩, step107928⟩, True.intro⟩, step107929⟩, True.intro⟩, step107930⟩, step107931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107932 : Forces 17 181 16 [1,3,0,12,0,8,0,14,9,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a41728e626394834618830c2),(4,p 0x430a0c59b314916a41728e622394834618830c2),(12,p 0x4309cc59b314916a41524e622394834518828c2),(8,p 0x42d98c5992d4914a41320e61e294824418820c2),(4,p 0x6d9318b2e5292447398314a1c318818c2),(2,p 0x1b318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step107933 : Forces 17 181 16 [1,3,15,12,0,8,0,14,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a50739c294a)] ?_
  decide +kernel

theorem step107934 : Forces 17 181 16 [1,3,0,12,15,8,0,14,9,0,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step107935 : Forces 17 181 16 [1,3,0,12,0,8,15,14,9,0,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step107936 : Forces 17 181 16 [1,3,0,12,0,8,0,14,9,15,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c6b14318918c41728e626394834618830c2),(555,p 0x85b318b18c51320e61a314824418820c2)] ?_
  decide +kernel

theorem step135995 : Forces 17 181 17 [1,3,0,12,0,8,0,14,9,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b314918a41728e626394834618830c2),(4,p 0x2141ac20d59b314916a41728e622394834618830c2),(12,p 0x2141ac1cd59b314916a41524e622394834518828c2),(8,p 0x109ad6192d4914a41320e61e294824418820c2),(4,p 0x35ad2e5292447398314a1c318818c2),(2,p 0x35ad14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step135996 : Forces 17 181 17 [1,3,16,12,0,8,0,14,9,0,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0d6106acc98a48b520a9273111ca40c51862883142),(333,p 0x109cd6192d4914a41320e61a3148),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step135997 : Forces 17 181 17 [1,3,0,12,16,8,0,14,9,0,10,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d6106acd98a48c520b94730939439c834618830c2)] ?_
  decide +kernel

theorem step160319 : Forces 17 181 18 [1,3,0,12,0,8,16,14,9,0,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step173249 : Forces 17 181 19 [1,3,17,12,0,8,16,14,9,0,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step173250 : Forces 17 181 19 [1,3,17,12,18,8,16,14,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step177070 : Forces 17 181 20 [1,3,17,12,0,8,16,14,9,18,10,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177071 : Forces 17 181 20 [1,3,17,12,19,8,16,14,9,18,10,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 43 ?_
  decide +kernel

theorem step177072 : Forces 17 181 20 [1,3,17,12,0,8,16,14,9,18,10,15,19,6,5,2] [] Required := by
  refine collision 1 4 12 16 32 ?_
  decide +kernel

theorem step173251 : Forces 17 181 19 [1,3,17,12,0,8,16,14,9,18,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173252 : Forces 17 181 19 [1,3,17,12,0,8,16,14,9,0,10,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step160320 : Forces 17 181 18 [1,3,17,12,0,8,16,14,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173251⟩, True.intro⟩, True.intro⟩, step173252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160321 : Forces 17 181 18 [1,3,0,12,17,8,16,14,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173253 : Forces 17 181 19 [1,3,0,12,0,8,16,14,9,17,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173254 : Forces 17 181 19 [1,3,18,12,0,8,16,14,9,17,10,15,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 30 ?_
  decide +kernel

theorem step173255 : Forces 17 181 19 [1,3,0,12,18,8,16,14,9,17,10,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 42 ?_
  decide +kernel

theorem step173256 : Forces 17 181 19 [1,3,0,12,0,8,16,14,9,17,10,15,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160322 : Forces 17 181 18 [1,3,0,12,0,8,16,14,9,17,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173254⟩, True.intro⟩, step173255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160323 : Forces 17 181 18 [1,3,0,12,0,8,16,14,9,0,10,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step135998 : Forces 17 181 17 [1,3,0,12,0,8,16,14,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160320⟩, True.intro⟩, step160321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160322⟩, True.intro⟩, True.intro⟩, step160323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135999 : Forces 17 181 17 [1,3,0,12,0,8,0,14,9,16,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136000 : Forces 17 181 17 [1,3,0,12,0,8,0,14,9,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b314918a41728e626394834618830c2),(4,p 0x1b314916a41728e622394834618830c2),(12,p 0x1b314916a41524e622394834518828c2),(8,p 0x192d4914a41320e61e294824418820c2),(4,p 0x2e5292447398314a1c318818c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step107937 : Forces 17 181 16 [1,3,0,12,0,8,0,14,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135996⟩, True.intro⟩, step135997⟩, True.intro⟩, step135998⟩, True.intro⟩, True.intro⟩, step135999⟩, True.intro⟩, True.intro⟩, step136000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107938 : Forces 17 181 16 [1,3,0,12,0,8,0,14,9,0,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(152,p 0x10a0c59d314916a41728e626414834618830c2),(303,p 0x10a0c599314916a41524e622394834618830c2),(303,p 0x109ac5992d4916a41324e61e314824418820c2),(454,p 0xe98c5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step87654 : Forces 17 181 15 [1,3,0,12,0,8,0,14,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107933⟩, True.intro⟩, step107934⟩, True.intro⟩, step107935⟩, True.intro⟩, True.intro⟩, step107936⟩, True.intro⟩, step107937⟩, step107938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107939 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step107940 : Forces 17 181 16 [1,3,15,12,0,8,0,0,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step107941 : Forces 17 181 16 [1,3,0,12,15,8,0,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step107942 : Forces 17 181 16 [1,3,0,12,0,8,15,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step107943 : Forces 17 181 16 [1,3,0,12,0,8,0,15,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step136001 : Forces 17 181 17 [1,3,0,12,0,8,0,0,9,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136002 : Forces 17 181 17 [1,3,16,12,0,8,0,0,9,14,10,15,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x835a4d11ce61a2948),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step136003 : Forces 17 181 17 [1,3,0,12,16,8,0,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136004 : Forces 17 181 17 [1,3,0,12,0,8,16,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step136005 : Forces 17 181 17 [1,3,0,12,0,8,0,16,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136006 : Forces 17 181 17 [1,3,0,12,0,8,0,0,9,14,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x65728e626394834618830c2),(4,p 0x5d728e622394834618830c2),(12,p 0x5d524e622394834518828c2),(8,p 0x55320e61e294824418820c2),(4,p 0x11447398314a1c318818c2),(2,p 0x44739c294a1c318818c2)] ?_
  decide +kernel

theorem step107944 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136002⟩, True.intro⟩, step136003⟩, True.intro⟩, step136004⟩, step136005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107945 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,14,10,0,15,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c58d62863125d728e622394834618830c2),(333,p 0x3a631655320e61a314824418820c2)] ?_
  decide +kernel

theorem step87655 : Forces 17 181 15 [1,3,0,12,0,8,0,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107940⟩, True.intro⟩, step107941⟩, True.intro⟩, step107942⟩, step107943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107944⟩, step107945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107946 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629265728e626394834618830c2),(4,p 0x42835841ab3662925d728e622394834618830c2),(12,p 0x42835839ab3662925d524e622394834518828c2),(8,p 0x2135ac325a9255320e61e294824418820c2),(4,p 0xd6b4b94a491447398314a1c318818c2),(2,p 0xd6b4529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step107947 : Forces 17 181 16 [1,3,15,12,0,8,0,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529444739c294a)] ?_
  decide +kernel

theorem step107948 : Forces 17 181 16 [1,3,0,12,15,8,0,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 9998 [(278,p 0x2141ac20d59b314932b94730939439c834618830c2),(278,p 0x2141ac20d59b31492eb94730839439c834618830c2),(277,p 0x2141ac1cd59931492ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step136007 : Forces 17 181 17 [1,3,0,12,0,8,15,0,9,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136008 : Forces 17 181 17 [1,3,16,12,0,8,15,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(313,p 0x10a0d6106acc98a49729071283111ca40c51862883142),(1249,p 0x84d6b0b96a49321071a2948),(2188,p 0x14a508420294a)] ?_
  decide +kernel

theorem step136009 : Forces 17 181 17 [1,3,0,12,16,8,15,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160324 : Forces 17 181 18 [1,3,0,12,0,8,15,16,9,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160325 : Forces 17 181 18 [1,3,17,12,0,8,15,16,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x42835841ab3262922d4814a3911ca40c51862883142),(555,p 0x2139ac325a9229481e3148)] ?_
  decide +kernel

theorem step160326 : Forces 17 181 18 [1,3,0,12,17,8,15,16,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step173257 : Forces 17 181 19 [1,3,0,12,0,8,15,16,9,17,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step177073 : Forces 17 181 20 [1,3,18,12,0,8,15,16,9,17,10,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177074 : Forces 17 181 20 [1,3,18,12,19,8,15,16,9,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step177075 : Forces 17 181 20 [1,3,18,12,0,8,15,16,9,17,10,14,19,6,5,2] [] Required := by
  refine collision 2 4 12 15 30 ?_
  decide +kernel

theorem step173258 : Forces 17 181 19 [1,3,18,12,0,8,15,16,9,17,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173259 : Forces 17 181 19 [1,3,0,12,18,8,15,16,9,17,10,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 41 ?_
  decide +kernel

theorem step173260 : Forces 17 181 19 [1,3,0,12,0,8,15,16,9,17,10,14,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160327 : Forces 17 181 18 [1,3,0,12,0,8,15,16,9,17,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173258⟩, True.intro⟩, step173259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160328 : Forces 17 181 18 [1,3,0,12,0,8,15,16,9,0,10,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136010 : Forces 17 181 17 [1,3,0,12,0,8,15,16,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160325⟩, True.intro⟩, step160326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160327⟩, True.intro⟩, True.intro⟩, step160328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160329 : Forces 17 181 18 [1,3,0,12,0,8,15,0,9,16,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173261 : Forces 17 181 19 [1,3,17,12,0,8,15,0,9,16,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step173262 : Forces 17 181 19 [1,3,17,12,18,8,15,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173263 : Forces 17 181 19 [1,3,17,12,0,8,15,18,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 0 4 6 8 33 ?_
  decide +kernel

theorem step173264 : Forces 17 181 19 [1,3,17,12,0,8,15,0,9,16,10,14,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step160330 : Forces 17 181 18 [1,3,17,12,0,8,15,0,9,16,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173262⟩, True.intro⟩, True.intro⟩, step173263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160331 : Forces 17 181 18 [1,3,0,12,17,8,15,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step160332 : Forces 17 181 18 [1,3,0,12,0,8,15,17,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step160333 : Forces 17 181 18 [1,3,0,12,0,8,15,0,9,16,10,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136011 : Forces 17 181 17 [1,3,0,12,0,8,15,0,9,16,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160330⟩, True.intro⟩, step160331⟩, True.intro⟩, True.intro⟩, step160332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136012 : Forces 17 181 17 [1,3,0,12,0,8,15,0,9,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107949 : Forces 17 181 16 [1,3,0,12,0,8,15,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136008⟩, True.intro⟩, step136009⟩, True.intro⟩, True.intro⟩, step136010⟩, True.intro⟩, step136011⟩, True.intro⟩, True.intro⟩, step136012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107950 : Forces 17 181 16 [1,3,0,12,0,8,0,15,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step107951 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,15,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step107952 : Forces 17 181 16 [1,3,0,12,0,8,0,0,9,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629265728e626394834618830c2),(4,p 0x3662925d728e622394834618830c2),(12,p 0x3662925d524e622394834518828c2),(8,p 0x325a9255320e61e294824418820c2),(4,p 0xb94a491447398314a1c318818c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step87656 : Forces 17 181 15 [1,3,0,12,0,8,0,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107947⟩, True.intro⟩, step107948⟩, True.intro⟩, step107949⟩, step107950⟩, True.intro⟩, step107951⟩, True.intro⟩, True.intro⟩, step107952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87657 : Forces 17 181 15 [1,3,0,12,0,8,0,0,9,0,10,0,14,6,5,2] [] Required := by
  refine priced 73 [(4,p 0x21418b3662925d728e622394834618830c2),(1,p 0x21398b325a925d320e61e31482c418820c2),(3,p 0x1d318b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step71335 : Forces 17 181 14 [1,3,0,12,0,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87651⟩, True.intro⟩, step87652⟩, True.intro⟩, step87653⟩, step87654⟩, True.intro⟩, step87655⟩, True.intro⟩, step87656⟩, step87657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52444 : Forces 17 181 13 [1,3,0,12,0,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71335
  decide +kernel

theorem step52445 : Forces 17 181 13 [1,3,0,0,12,8,0,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(394,p 0x861418b36629265728e612728f34618830c2),(99,p 0x861418b3662925d524e612728f34618830c2),(158,p 0x8613d8b3262925d524e612728f34618830c2),(197,p 0x859318b2e5a924d11ce60e728b1c318818c2),(533,p 0x3ac98c59729492678e730b1c318818c2),(79,p 0x14a50739c2108),(118,p 0x39ce)] ?_
  decide +kernel

theorem step87658 : Forces 17 181 15 [1,3,0,0,0,8,12,0,9,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step87659 : Forces 17 181 15 [1,3,14,0,0,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step107953 : Forces 17 181 16 [1,3,0,14,0,8,12,0,9,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107954 : Forces 17 181 16 [1,3,15,14,0,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step107955 : Forces 17 181 16 [1,3,0,14,15,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10c2831664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step107956 : Forces 17 181 16 [1,3,0,14,0,8,12,15,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(129,p 0x2185062cd98a48c5205a8e29462641483c618830c2),(129,p 0x2185062cd98a48c5205a8e294626394834618830c2),(129,p 0x2185062cc98a48b5205a8e294626394834618830c2),(839,p 0x85d318b325a9229481e314824418820c2),(64,p 0xdb263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step136013 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,15,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136014 : Forces 17 181 17 [1,3,16,14,0,8,12,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step136015 : Forces 17 181 17 [1,3,0,14,16,8,12,0,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step136016 : Forces 17 181 17 [1,3,0,14,0,8,12,16,9,15,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step160334 : Forces 17 181 18 [1,3,0,14,0,8,12,0,9,15,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160335 : Forces 17 181 18 [1,3,17,14,0,8,12,0,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step160336 : Forces 17 181 18 [1,3,0,14,17,8,12,0,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step160337 : Forces 17 181 18 [1,3,0,14,0,8,12,17,9,15,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160338 : Forces 17 181 18 [1,3,0,14,0,8,12,0,9,15,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136017 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,15,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160335⟩, True.intro⟩, step160336⟩, True.intro⟩, True.intro⟩, step160337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136018 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,15,10,0,16,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x426b16318a2a4a0e25061e394824418820c2),(385,p 0x1d318b2a4a0e21061e314824418820c2),(769,p 0xd98c59321071e294824318818c2)] ?_
  decide +kernel

theorem step107957 : Forces 17 181 16 [1,3,0,14,0,8,12,0,9,15,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136014⟩, True.intro⟩, step136015⟩, True.intro⟩, True.intro⟩, step136016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136017⟩, step136018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136019 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,0,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136020 : Forces 17 181 17 [1,3,16,14,0,8,12,0,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136021 : Forces 17 181 17 [1,3,0,14,16,8,12,0,9,0,10,15,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b94838a4184a0a34618830c2)] ?_
  decide +kernel

theorem step136022 : Forces 17 181 17 [1,3,0,14,0,8,12,16,9,0,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136023 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,16,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step136024 : Forces 17 181 17 [1,3,0,14,0,8,12,0,9,0,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107958 : Forces 17 181 16 [1,3,0,14,0,8,12,0,9,0,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136020⟩, True.intro⟩, step136021⟩, True.intro⟩, True.intro⟩, step136022⟩, True.intro⟩, step136023⟩, True.intro⟩, True.intro⟩, step136024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107959 : Forces 17 181 16 [1,3,0,14,0,8,12,0,9,0,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step87660 : Forces 17 181 15 [1,3,0,14,0,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107954⟩, True.intro⟩, step107955⟩, True.intro⟩, True.intro⟩, step107956⟩, True.intro⟩, step107957⟩, True.intro⟩, step107958⟩, step107959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87661 : Forces 17 181 15 [1,3,0,0,14,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x430a0c59b31492e5a0e290612828f34618830c2),(370,p 0xd98c61729491084091c318818c2)] ?_
  decide +kernel

theorem step87662 : Forces 17 181 15 [1,3,0,0,0,8,12,14,9,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c59b314918a40b51c528c4cf34618830c2),(513,p 0x10ba631664b52452903cd24418820c2),(256,p 0x6cc63052942c91c318818c2)] ?_
  decide +kernel

theorem step107960 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step107961 : Forces 17 181 16 [1,3,15,0,0,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step136025 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,14,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136026 : Forces 17 181 17 [1,3,16,15,0,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136027 : Forces 17 181 17 [1,3,0,15,16,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136028 : Forces 17 181 17 [1,3,0,15,0,8,12,16,9,14,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x430a0c58e6286312318826414834618830c2),(111,p 0x10be6b16318a1e314824418820c2),(889,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step160339 : Forces 17 181 18 [1,3,0,15,0,8,12,0,9,14,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160340 : Forces 17 181 18 [1,3,17,15,0,8,12,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step160341 : Forces 17 181 18 [1,3,0,15,17,8,12,0,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step160342 : Forces 17 181 18 [1,3,0,15,0,8,12,17,9,14,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160343 : Forces 17 181 18 [1,3,0,15,0,8,12,0,9,14,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136029 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,14,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160340⟩, True.intro⟩, step160341⟩, True.intro⟩, True.intro⟩, step160342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136030 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,14,10,0,16,6,5,2] [] Required := by
  refine priced 10000 [(769,p 0x426b16318a2a4a0e25061e394824418820c2),(385,p 0x1d318b2a4a0e21061e314824418820c2),(769,p 0xd98c59321071e294824318818c2)] ?_
  decide +kernel

theorem step107962 : Forces 17 181 16 [1,3,0,15,0,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136026⟩, True.intro⟩, step136027⟩, True.intro⟩, True.intro⟩, step136028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136029⟩, step136030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107963 : Forces 17 181 16 [1,3,0,0,15,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step107964 : Forces 17 181 16 [1,3,0,0,0,8,12,15,9,14,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step136031 : Forces 17 181 17 [1,3,0,0,0,8,12,0,9,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step136032 : Forces 17 181 17 [1,3,16,0,0,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step160344 : Forces 17 181 18 [1,3,0,16,0,8,12,0,9,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160345 : Forces 17 181 18 [1,3,17,16,0,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step160346 : Forces 17 181 18 [1,3,0,16,17,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173265 : Forces 17 181 19 [1,3,0,16,0,8,12,17,9,14,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173266 : Forces 17 181 19 [1,3,18,16,0,8,12,17,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 38 ?_
  decide +kernel

theorem step173267 : Forces 17 181 19 [1,3,0,16,18,8,12,17,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step173268 : Forces 17 181 19 [1,3,0,16,0,8,12,17,9,14,10,15,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160347 : Forces 17 181 18 [1,3,0,16,0,8,12,17,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173266⟩, True.intro⟩, step173267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160348 : Forces 17 181 18 [1,3,0,16,0,8,12,0,9,14,10,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step136033 : Forces 17 181 17 [1,3,0,16,0,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160345⟩, True.intro⟩, step160346⟩, True.intro⟩, True.intro⟩, step160347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136034 : Forces 17 181 17 [1,3,0,0,16,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136035 : Forces 17 181 17 [1,3,0,0,0,8,12,16,9,14,10,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136036 : Forces 17 181 17 [1,3,0,0,0,8,12,0,9,14,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41c520c4cf34618830c2),(4,p 0x5cb41c520c44f34618830c2),(12,p 0x5ca41c4a0c44f34518828c2),(8,p 0x54941c420c3cb24418820c2),(4,p 0x22420e3491c318818c2),(2,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step107965 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136032⟩, step136033⟩, step136034⟩, True.intro⟩, True.intro⟩, step136035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107966 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,14,10,0,15,6,5,2] [] Required := by
  refine priced 9996 [(123,p 0x10a0c590628731264b41c5a0c5533c718838c2),(247,p 0x10a0c58f6286b1264b41c5a0c4d134618830c2),(371,p 0x19318b26420e34b1c318818c2),(1358,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step87663 : Forces 17 181 15 [1,3,0,0,0,8,12,0,9,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107961⟩, step107962⟩, step107963⟩, True.intro⟩, True.intro⟩, step107964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107965⟩, step107966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107967 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step107968 : Forces 17 181 16 [1,3,15,0,0,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step136037 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,0,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136038 : Forces 17 181 17 [1,3,16,15,0,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step136039 : Forces 17 181 17 [1,3,0,15,16,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step160349 : Forces 17 181 18 [1,3,0,15,0,8,12,16,9,0,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160350 : Forces 17 181 18 [1,3,17,15,0,8,12,16,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step160351 : Forces 17 181 18 [1,3,0,15,17,8,12,16,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step160352 : Forces 17 181 18 [1,3,0,15,0,8,12,16,9,17,10,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step160353 : Forces 17 181 18 [1,3,0,15,0,8,12,16,9,0,10,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step136040 : Forces 17 181 17 [1,3,0,15,0,8,12,16,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160350⟩, True.intro⟩, step160351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160352⟩, True.intro⟩, True.intro⟩, step160353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160354 : Forces 17 181 18 [1,3,0,15,0,8,12,0,9,16,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160355 : Forces 17 181 18 [1,3,17,15,0,8,12,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step160356 : Forces 17 181 18 [1,3,0,15,17,8,12,0,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 40 ?_
  decide +kernel

theorem step160357 : Forces 17 181 18 [1,3,0,15,0,8,12,17,9,16,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160358 : Forces 17 181 18 [1,3,0,15,0,8,12,0,9,16,10,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136041 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,16,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160355⟩, True.intro⟩, step160356⟩, True.intro⟩, True.intro⟩, step160357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136042 : Forces 17 181 17 [1,3,0,15,0,8,12,0,9,0,10,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step107969 : Forces 17 181 16 [1,3,0,15,0,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136038⟩, True.intro⟩, step136039⟩, True.intro⟩, True.intro⟩, step136040⟩, True.intro⟩, step136041⟩, True.intro⟩, True.intro⟩, step136042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107970 : Forces 17 181 16 [1,3,0,0,15,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(371,p 0x2141ac20d59b31492e520e290612828f34618830c2),(370,p 0x1ad69729491084091c318818c2)] ?_
  decide +kernel

theorem step107971 : Forces 17 181 16 [1,3,0,0,0,8,12,15,9,0,10,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step107972 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,15,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step107973 : Forces 17 181 16 [1,3,0,0,0,8,12,0,9,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step87664 : Forces 17 181 15 [1,3,0,0,0,8,12,0,9,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107968⟩, step107969⟩, step107970⟩, True.intro⟩, True.intro⟩, step107971⟩, True.intro⟩, step107972⟩, True.intro⟩, True.intro⟩, step107973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87665 : Forces 17 181 15 [1,3,0,0,0,8,12,0,9,0,10,0,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71336 : Forces 17 181 14 [1,3,0,0,0,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87659⟩, step87660⟩, step87661⟩, True.intro⟩, True.intro⟩, step87662⟩, True.intro⟩, step87663⟩, True.intro⟩, step87664⟩, step87665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52446 : Forces 17 181 13 [1,3,0,0,0,8,12,0,9,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71336
  decide +kernel

end Pure17L181
