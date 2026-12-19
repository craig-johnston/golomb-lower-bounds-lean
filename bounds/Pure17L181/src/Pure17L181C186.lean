import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75914 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,7,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step75915 : Forces 17 181 15 [1,3,14,0,0,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step95410 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step95411 : Forces 17 181 16 [1,3,15,14,0,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10001 [(357,p 0x2185062cd98a49729071283111ca40c51862883142),(1072,p 0x216cc62cb96a49321071a2948),(2142,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step120239 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120240 : Forces 17 181 17 [1,3,16,14,15,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c5972d49264a0e)] ?_
  decide +kernel

theorem step120241 : Forces 17 181 17 [1,3,0,14,15,12,9,16,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step150436 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150437 : Forces 17 181 18 [1,3,17,14,15,12,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150438 : Forces 17 181 18 [1,3,0,14,15,12,9,17,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step150439 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,7,17,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step150440 : Forces 17 181 18 [1,3,0,14,15,12,9,0,10,16,7,0,17,5,6,2] [] Required := by
  refine priced 16 [(1,p 0x21418b18c50c624b948389418420a34518828c2),(1,p 0x6cc62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step120242 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150439⟩, step150440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120243 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,7,16,0,5,6,2] [] Required := by
  refine priced 10003 [(370,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(371,p 0x8506b083566cc524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step120244 : Forces 17 181 17 [1,3,0,14,15,12,9,0,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step95412 : Forces 17 181 16 [1,3,0,14,15,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120241⟩, True.intro⟩, step120242⟩, True.intro⟩, step120243⟩, step120244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120245 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step120246 : Forces 17 181 17 [1,3,16,14,0,12,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step120247 : Forces 17 181 17 [1,3,0,14,16,12,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10004 [(667,p 0x430a0c59b314918a40b51c528c34618830c2),(333,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step120248 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,16,7,0,0,5,6,2] [] Required := by
  refine priced 9996 [(222,p 0x430a0c58e6286312318826414834618830c2),(222,p 0x2184f62c631431892239482c518828c2),(889,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step150441 : Forces 17 181 18 [1,3,0,14,0,12,9,15,10,0,7,16,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step150442 : Forces 17 181 18 [1,3,17,14,0,12,9,15,10,0,7,16,0,5,6,2] [] Required := by
  refine collision 1 4 6 9 34 ?_
  decide +kernel

theorem step150443 : Forces 17 181 18 [1,3,0,14,17,12,9,15,10,0,7,16,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step150444 : Forces 17 181 18 [1,3,0,14,0,12,9,15,10,17,7,16,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step150445 : Forces 17 181 18 [1,3,0,14,0,12,9,15,10,0,7,16,17,5,6,2] [] Required := by
  refine collision 5 9 11 16 46 ?_
  decide +kernel

theorem step120249 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,7,16,0,5,6,2] [] Required := by
  refine splitGap ?_ step150441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150442⟩, True.intro⟩, step150443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150444⟩, True.intro⟩, True.intro⟩, step150445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120250 : Forces 17 181 17 [1,3,0,14,0,12,9,15,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95413 : Forces 17 181 16 [1,3,0,14,0,12,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120246⟩, True.intro⟩, step120247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120248⟩, True.intro⟩, step120249⟩, step120250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120251 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step120252 : Forces 17 181 17 [1,3,16,14,0,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x42c98c59321071a2948),(1,p 0xdb2631644841c314a)] ?_
  decide +kernel

theorem step150446 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150447 : Forces 17 181 18 [1,3,17,14,16,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150448 : Forces 17 181 18 [1,3,0,14,16,12,9,17,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step170530 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,15,7,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170531 : Forces 17 181 19 [1,3,18,14,16,12,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step170532 : Forces 17 181 19 [1,3,0,14,16,12,9,18,10,15,7,17,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step170533 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,15,7,17,18,5,6,2] [] Required := by
  refine collision 3 6 10 13 42 ?_
  decide +kernel

theorem step150449 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150450 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,15,7,0,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step120253 : Forces 17 181 17 [1,3,0,14,16,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150449⟩, step150450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120254 : Forces 17 181 17 [1,3,0,14,0,12,9,16,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step120255 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,7,16,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(256,p 0x6b5a4c841c294a1c318818c2),(513,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step120256 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,15,7,0,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95414 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120252⟩, True.intro⟩, step120253⟩, True.intro⟩, True.intro⟩, step120254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120255⟩, step120256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120257 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,0,7,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step120258 : Forces 17 181 17 [1,3,16,14,0,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step150451 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,0,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step150452 : Forces 17 181 18 [1,3,17,14,16,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150453 : Forces 17 181 18 [1,3,0,14,16,12,9,17,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step170534 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,17,7,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170535 : Forces 17 181 19 [1,3,18,14,16,12,9,0,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step170536 : Forces 17 181 19 [1,3,0,14,16,12,9,18,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step170537 : Forces 17 181 19 [1,3,0,14,16,12,9,0,10,17,7,15,18,5,6,2] [] Required := by
  refine collision 3 7 10 15 51 ?_
  decide +kernel

theorem step150454 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,17,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150455 : Forces 17 181 18 [1,3,0,14,16,12,9,0,10,0,7,15,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step120259 : Forces 17 181 17 [1,3,0,14,16,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150453⟩, True.intro⟩, step150454⟩, True.intro⟩, True.intro⟩, step150455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150456 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,0,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step150457 : Forces 17 181 18 [1,3,17,14,0,12,9,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 0 4 6 9 35 ?_
  decide +kernel

theorem step150458 : Forces 17 181 18 [1,3,0,14,17,12,9,16,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step170538 : Forces 17 181 19 [1,3,0,14,0,12,9,16,10,17,7,15,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step170539 : Forces 17 181 19 [1,3,18,14,0,12,9,16,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step170540 : Forces 17 181 19 [1,3,0,14,18,12,9,16,10,17,7,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step170541 : Forces 17 181 19 [1,3,0,14,0,12,9,16,10,17,7,15,18,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x26394834618830c2),(4,p 0x22394834618830c2),(12,p 0x22394834518828c2),(8,p 0x1e294824418820c2),(4,p 0x314a1c318818c2),(2,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step150459 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,17,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step170538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170539⟩, True.intro⟩, step170540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150460 : Forces 17 181 18 [1,3,0,14,0,12,9,16,10,0,7,15,17,5,6,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step120260 : Forces 17 181 17 [1,3,0,14,0,12,9,16,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150457⟩, True.intro⟩, step150458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150459⟩, True.intro⟩, True.intro⟩, step150460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150461 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,16,7,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step150462 : Forces 17 181 18 [1,3,17,14,0,12,9,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150463 : Forces 17 181 18 [1,3,0,14,17,12,9,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step150464 : Forces 17 181 18 [1,3,0,14,0,12,9,17,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step150465 : Forces 17 181 18 [1,3,0,14,0,12,9,0,10,16,7,15,17,5,6,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step120261 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,16,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step150461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150462⟩, True.intro⟩, step150463⟩, True.intro⟩, True.intro⟩, step150464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120262 : Forces 17 181 17 [1,3,0,14,0,12,9,0,10,0,7,15,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95415 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step120257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120258⟩, True.intro⟩, step120259⟩, True.intro⟩, True.intro⟩, step120260⟩, True.intro⟩, step120261⟩, True.intro⟩, True.intro⟩, step120262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95416 : Forces 17 181 16 [1,3,0,14,0,12,9,0,10,0,7,0,15,5,6,2] [] Required := by
  refine priced 42 [(3,p 0x10a0c59931492e520e250622394834518828c2),(2,p 0xd98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step75916 : Forces 17 181 15 [1,3,0,14,0,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95411⟩, True.intro⟩, step95412⟩, True.intro⟩, True.intro⟩, step95413⟩, True.intro⟩, step95414⟩, True.intro⟩, step95415⟩, step95416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95417 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,7,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step95418 : Forces 17 181 16 [1,3,15,0,14,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step120263 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step120264 : Forces 17 181 17 [1,3,16,15,14,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step120265 : Forces 17 181 17 [1,3,0,15,14,12,9,16,10,0,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step120266 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,16,7,0,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step120267 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,7,16,0,5,6,2] [] Required := by
  refine priced 10003 [(370,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(371,p 0x8506b083566cc524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step120268 : Forces 17 181 17 [1,3,0,15,14,12,9,0,10,0,7,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step95419 : Forces 17 181 16 [1,3,0,15,14,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120265⟩, True.intro⟩, step120266⟩, True.intro⟩, step120267⟩, step120268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95420 : Forces 17 181 16 [1,3,0,0,14,12,9,15,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10003 [(667,p 0x10c283166cc5245a902d4714a30f34618830c2),(666,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step120269 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,7,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step120270 : Forces 17 181 17 [1,3,16,0,14,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0xeb263164c841c2908),(1,p 0x3ac98c5884202108)] ?_
  decide +kernel

theorem step150466 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,7,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step150467 : Forces 17 181 18 [1,3,17,16,14,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step150468 : Forces 17 181 18 [1,3,0,16,14,12,9,17,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step150469 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,7,17,0,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x8506b0835641aa1cd499310716830a41442083c718838c2)] ?_
  decide +kernel

theorem step150470 : Forces 17 181 18 [1,3,0,16,14,12,9,0,10,15,7,0,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step120271 : Forces 17 181 17 [1,3,0,16,14,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step150466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150469⟩, step150470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120272 : Forces 17 181 17 [1,3,0,0,14,12,9,16,10,15,7,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step120273 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,7,16,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061282913c718838c2),(513,p 0xd6b489083891c318818c2),(256,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step120274 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,15,7,0,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95421 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,15,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step120269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120270⟩, step120271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120273⟩, step120274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120275 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,0,7,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step120276 : Forces 17 181 17 [1,3,16,0,14,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step120277 : Forces 17 181 17 [1,3,0,16,14,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine priced 10003 [(370,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(371,p 0x8506b083566cc524b9683894184a0a34618830c2)] ?_
  decide +kernel

theorem step120278 : Forces 17 181 17 [1,3,0,0,14,12,9,16,10,0,7,15,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step120279 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,16,7,15,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step120280 : Forces 17 181 17 [1,3,0,0,14,12,9,0,10,0,7,15,16,5,6,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step95422 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,7,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step120275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120276⟩, step120277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120278⟩, True.intro⟩, step120279⟩, True.intro⟩, True.intro⟩, step120280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95423 : Forces 17 181 16 [1,3,0,0,14,12,9,0,10,0,7,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75917 : Forces 17 181 15 [1,3,0,0,14,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step95417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95418⟩, step95419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95420⟩, True.intro⟩, step95421⟩, True.intro⟩, step95422⟩, step95423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75918 : Forces 17 181 15 [1,3,0,0,0,12,9,14,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(347,p 0x430a0c59b314918a40b51c528c4d134618830c2),(278,p 0x2185062cc98a48b5205a8e44f2c518828c2),(208,p 0x10b6631664b52452903cb24418820c2),(209,p 0x859318b2e5a923cb24418820c2),(69,p 0x6d9318b2e52923491c318818c2),(208,p 0x1b64c62c5a942c91c318818c2)] ?_
  decide +kernel

theorem step75919 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,14,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75920 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,7,14,0,5,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step75921 : Forces 17 181 15 [1,3,0,0,0,12,9,0,10,0,7,0,14,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b3262925ca41c4a0c4cf2c518828c2),(555,p 0x1d318b2e5a924c941c420c3cb24418820c2),(556,p 0xc98c597294922420e3491c318818c2)] ?_
  decide +kernel

theorem step58633 : Forces 17 181 14 [1,3,0,0,0,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75915⟩, step75916⟩, step75917⟩, True.intro⟩, True.intro⟩, step75918⟩, True.intro⟩, step75919⟩, True.intro⟩, step75920⟩, step75921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35365 : Forces 17 181 13 [1,3,0,0,0,12,9,0,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58633
  decide +kernel

theorem step35366 : Forces 17 181 13 [1,3,0,0,0,0,9,12,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(113,p 0x861418b366292314816a3954d134618830c2),(113,p 0x861418b366292314816a3954cf34618830c2),(113,p 0x861418b3262922d4816a3934cf34618830c2),(339,p 0x8613d8b3262922d4816a39344f2c518828c2),(339,p 0x42d98c5992d4914a4113cb24418820c2),(113,p 0x1b64c62cb94a48f3491c318818c2),(169,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step35367 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,12,7,0,0,5,6,2] [] Required := by
  refine priced 9998 [(190,p 0x861418b20c50e624c9883974d13c718838c2),(286,p 0x861418b1ac50c624b96839344f2c518828c2),(95,p 0x42d98c58c628a9283913cb24418820c2),(96,p 0x42d98c58c628a92838f3cb24418820c2),(95,p 0x2164c62c990838f34b24318818c2),(762,p 0x1d64c62c990838f34b24318818c2),(381,p 0x6962108)] ?_
  decide +kernel

theorem step35368 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,0,7,12,0,5,6,2] [] Required := by
  refine priced 9999 [(147,p 0x8506b0835684e524c9883974d13c718838c2),(147,p 0x8506b083566cc524c9683954cf34618830c2),(147,p 0x8506b083566cc524b96839344f34518828c2),(147,p 0x8506b0835664c524b96839344f34518828c2),(147,p 0x8506b0835664c524b96839344f2c518828c2),(589,p 0x294a10840d2c91c318818c2),(294,p 0x63182108)] ?_
  decide +kernel

theorem step35369 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,0,7,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524c9683954cf34618830c2),(51,p 0x4283166cc524b96839544f34618830c2),(100,p 0x427b1664c524b96839344f34518828c2),(244,p 0x42731664c524b94839344f34518828c2),(99,p 0x42731664c524b94839344f2c518828c2),(300,p 0x3a631664b524a9283913cd24418820c2),(191,p 0x3263165ca524990838f34b24318818c2),(4,p 0x3263165ca524990838f34b1c318818c2),(4,p 0x3263165ca524890838f34b1c318818c2),(144,p 0x3263165ca524890838f3491c318818c2),(78,p 0x6318294a10840d2c91c318818c2),(27,p 0xc630529421081a59218c6)] ?_
  decide +kernel

end Pure17L181
