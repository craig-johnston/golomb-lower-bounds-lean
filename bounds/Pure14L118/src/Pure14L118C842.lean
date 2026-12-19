import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38876 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step74006 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step74007 : Forces 14 118 12 [1,7,9,10,11,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step121409 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121410 : Forces 14 118 13 [1,7,9,10,12,4,11,0,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step121411 : Forces 14 118 13 [1,7,9,10,0,4,11,12,6,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step154825 : Forces 14 118 14 [1,7,9,10,0,4,11,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154826 : Forces 14 118 14 [1,7,9,10,13,4,11,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154827 : Forces 14 118 14 [1,7,9,10,0,4,11,13,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step154828 : Forces 14 118 14 [1,7,9,10,0,4,11,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121412 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step154825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154826⟩, True.intro⟩, True.intro⟩, step154827⟩, True.intro⟩, True.intro⟩, step154828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121413 : Forces 14 118 13 [1,7,9,10,0,4,11,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74008 : Forces 14 118 12 [1,7,9,10,0,4,11,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121410⟩, True.intro⟩, True.intro⟩, step121411⟩, True.intro⟩, step121412⟩, step121413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74009 : Forces 14 118 12 [1,7,9,10,0,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step74010 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74011 : Forces 14 118 12 [1,7,9,10,0,4,0,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38877 : Forces 14 118 11 [1,7,9,10,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74007⟩, True.intro⟩, step74008⟩, step74009⟩, True.intro⟩, step74010⟩, step74011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38878 : Forces 14 118 11 [1,7,9,0,10,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(114,p 0x6db354936a94730939478e41862083102),(113,p 0x6db354936a94730939478c41862083102),(114,p 0x6db35492ea94730939478c41862083102),(341,p 0x6db35492aa92730939478c41862083102),(1023,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step74012 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121414 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121415 : Forces 14 118 13 [1,7,9,11,12,4,10,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121416 : Forces 14 118 13 [1,7,9,11,0,4,10,12,6,0,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step154829 : Forces 14 118 14 [1,7,9,11,0,4,10,0,6,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154830 : Forces 14 118 14 [1,7,9,11,13,4,10,0,6,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step154831 : Forces 14 118 14 [1,7,9,11,0,4,10,13,6,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step154832 : Forces 14 118 14 [1,7,9,11,0,4,10,0,6,12,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121417 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step154829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154830⟩, True.intro⟩, True.intro⟩, step154831⟩, True.intro⟩, True.intro⟩, step154832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121418 : Forces 14 118 13 [1,7,9,11,0,4,10,0,6,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74013 : Forces 14 118 12 [1,7,9,11,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121415⟩, True.intro⟩, True.intro⟩, step121416⟩, True.intro⟩, step121417⟩, step121418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74014 : Forces 14 118 12 [1,7,9,0,11,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step74015 : Forces 14 118 12 [1,7,9,0,0,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step74016 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step74017 : Forces 14 118 12 [1,7,9,0,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38879 : Forces 14 118 11 [1,7,9,0,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74013⟩, step74014⟩, True.intro⟩, True.intro⟩, step74015⟩, True.intro⟩, step74016⟩, step74017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38880 : Forces 14 118 11 [1,7,9,0,0,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step38881 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step38882 : Forces 14 118 11 [1,7,9,0,0,4,0,0,6,0,10,3,2] [] Required := by
  refine priced 33 [(3,p 0x366a9255324e61e68c41842082102),(2,p 0x14a5134473986922106),(2,p 0x52944cf1ce61a2108),(2,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step20949 : Forces 14 118 10 [1,7,9,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38877⟩, step38878⟩, True.intro⟩, step38879⟩, step38880⟩, True.intro⟩, step38881⟩, step38882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38883 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step74018 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step74019 : Forces 14 118 12 [1,7,10,9,11,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step121419 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121420 : Forces 14 118 13 [1,7,10,9,12,4,11,0,6,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step121421 : Forces 14 118 13 [1,7,10,9,0,4,11,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step121422 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121423 : Forces 14 118 13 [1,7,10,9,0,4,11,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74020 : Forces 14 118 12 [1,7,10,9,0,4,11,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121420⟩, True.intro⟩, True.intro⟩, step121421⟩, True.intro⟩, step121422⟩, step121423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74021 : Forces 14 118 12 [1,7,10,9,0,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74022 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74023 : Forces 14 118 12 [1,7,10,9,0,4,0,0,6,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step38884 : Forces 14 118 11 [1,7,10,9,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74019⟩, True.intro⟩, step74020⟩, step74021⟩, True.intro⟩, step74022⟩, step74023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38885 : Forces 14 118 11 [1,7,0,9,10,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74024 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121424 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121425 : Forces 14 118 13 [1,7,11,9,12,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121426 : Forces 14 118 13 [1,7,11,9,0,4,10,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121427 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step154833 : Forces 14 118 14 [1,7,11,9,0,4,10,0,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step154834 : Forces 14 118 14 [1,7,11,9,13,4,10,0,6,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154835 : Forces 14 118 14 [1,7,11,9,0,4,10,13,6,0,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step154836 : Forces 14 118 14 [1,7,11,9,0,4,10,0,6,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step121428 : Forces 14 118 13 [1,7,11,9,0,4,10,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step154833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154834⟩, True.intro⟩, True.intro⟩, step154835⟩, True.intro⟩, step154836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74025 : Forces 14 118 12 [1,7,11,9,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121425⟩, True.intro⟩, True.intro⟩, step121426⟩, True.intro⟩, step121427⟩, step121428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74026 : Forces 14 118 12 [1,7,0,9,11,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step121429 : Forces 14 118 13 [1,7,0,9,0,4,10,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121430 : Forces 14 118 13 [1,7,12,9,0,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121431 : Forces 14 118 13 [1,7,0,9,12,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step121432 : Forces 14 118 13 [1,7,0,9,0,4,10,11,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step121433 : Forces 14 118 13 [1,7,0,9,0,4,10,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step74027 : Forces 14 118 12 [1,7,0,9,0,4,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121430⟩, True.intro⟩, step121431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121432⟩, step121433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74028 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290622394834518828c2),(278,p 0x366ad435692a520e290622394834418820c2),(555,p 0x366ad435692a520e25061e394834418820c2)] ?_
  decide +kernel

theorem step74029 : Forces 14 118 12 [1,7,0,9,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38886 : Forces 14 118 11 [1,7,0,9,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74025⟩, True.intro⟩, step74026⟩, True.intro⟩, True.intro⟩, step74027⟩, True.intro⟩, step74028⟩, step74029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74030 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121434 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step121435 : Forces 14 118 13 [1,7,11,9,12,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121436 : Forces 14 118 13 [1,7,11,9,0,4,12,10,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step121437 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step154837 : Forces 14 118 14 [1,7,11,9,0,4,0,10,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step154838 : Forces 14 118 14 [1,7,11,9,13,4,0,10,6,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154839 : Forces 14 118 14 [1,7,11,9,0,4,13,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step154840 : Forces 14 118 14 [1,7,11,9,0,4,0,10,6,13,12,3,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step121438 : Forces 14 118 13 [1,7,11,9,0,4,0,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step154837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154838⟩, True.intro⟩, step154839⟩, True.intro⟩, True.intro⟩, step154840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74031 : Forces 14 118 12 [1,7,11,9,0,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121435⟩, True.intro⟩, step121436⟩, True.intro⟩, True.intro⟩, step121437⟩, step121438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74032 : Forces 14 118 12 [1,7,0,9,11,4,0,10,6,0,0,3,2] [] Required := by
  refine priced 10004 [(444,p 0x36d9aa48d520a94730939441c83c618830c2),(223,p 0x36d9aa48d520a94730939439c834618830c2),(444,p 0x1b294a1e39cc1c318818c2),(222,p 0xd94a50739c18c6)] ?_
  decide +kernel

theorem step121439 : Forces 14 118 13 [1,7,0,9,0,4,11,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121440 : Forces 14 118 13 [1,7,12,9,0,4,11,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step121441 : Forces 14 118 13 [1,7,0,9,12,4,11,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step121442 : Forces 14 118 13 [1,7,0,9,0,4,11,10,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step121443 : Forces 14 118 13 [1,7,0,9,0,4,11,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74033 : Forces 14 118 12 [1,7,0,9,0,4,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121440⟩, True.intro⟩, step121441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121442⟩, step121443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74034 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad435691ab41528e626394834618830c2),(185,p 0x1b356a1ab49524e61e31482c418820c2),(185,p 0x739c18c6)] ?_
  decide +kernel

theorem step74035 : Forces 14 118 12 [1,7,0,9,0,4,0,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38887 : Forces 14 118 11 [1,7,0,9,0,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74031⟩, True.intro⟩, step74032⟩, True.intro⟩, step74033⟩, True.intro⟩, True.intro⟩, step74034⟩, step74035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38888 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25d528e622394834618830c2),(527,p 0x6cd5a86ad255524e61e31482c418820c2)] ?_
  decide +kernel

theorem step74036 : Forces 14 118 12 [1,7,0,9,0,4,0,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step74037 : Forces 14 118 12 [1,7,11,9,0,4,0,0,6,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step74038 : Forces 14 118 12 [1,7,0,9,11,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step74039 : Forces 14 118 12 [1,7,0,9,0,4,11,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121444 : Forces 14 118 13 [1,7,0,9,0,4,0,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170743 : Forces 14 118 15 [1,7,12,9,0,4,0,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step170744 : Forces 14 118 15 [1,7,12,9,14,4,0,11,6,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cd52452904c939839ca),(2,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step170745 : Forces 14 118 15 [1,7,12,9,0,4,14,11,6,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step170746 : Forces 14 118 15 [1,7,12,9,0,4,0,11,6,14,10,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step154841 : Forces 14 118 14 [1,7,12,9,0,4,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170744⟩, True.intro⟩, step170745⟩, True.intro⟩, True.intro⟩, step170746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121445 : Forces 14 118 13 [1,7,12,9,0,4,0,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154841
  decide +kernel

theorem step121446 : Forces 14 118 13 [1,7,0,9,12,4,0,11,6,0,10,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step170747 : Forces 14 118 15 [1,7,0,9,0,4,12,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170748 : Forces 14 118 15 [1,7,14,9,0,4,12,11,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step170749 : Forces 14 118 15 [1,7,0,9,14,4,12,11,6,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step170750 : Forces 14 118 15 [1,7,0,9,0,4,12,11,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step154842 : Forces 14 118 14 [1,7,0,9,0,4,12,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step170747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170748⟩, True.intro⟩, step170749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121447 : Forces 14 118 13 [1,7,0,9,0,4,12,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154842
  decide +kernel

theorem step121448 : Forces 14 118 13 [1,7,0,9,0,4,0,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step74040 : Forces 14 118 12 [1,7,0,9,0,4,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step121444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121445⟩, True.intro⟩, step121446⟩, True.intro⟩, step121447⟩, True.intro⟩, True.intro⟩, step121448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74041 : Forces 14 118 12 [1,7,0,9,0,4,0,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step38889 : Forces 14 118 11 [1,7,0,9,0,4,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step74036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74037⟩, True.intro⟩, step74038⟩, True.intro⟩, step74039⟩, step74040⟩, True.intro⟩, step74041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20950 : Forces 14 118 10 [1,7,0,9,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38884⟩, True.intro⟩, step38885⟩, True.intro⟩, step38886⟩, step38887⟩, True.intro⟩, step38888⟩, step38889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38890 : Forces 14 118 11 [1,7,0,0,9,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step38891 : Forces 14 118 11 [1,7,10,0,9,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(114,p 0x6db354936a94730939478e41862083102),(113,p 0x6db354936a94730939478c41862083102),(114,p 0x6db35492ea94730939478c41862083102),(341,p 0x6db35492aa92730939478c41862083102),(1023,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step38892 : Forces 14 118 11 [1,7,0,10,9,4,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74042 : Forces 14 118 12 [1,7,0,0,9,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74043 : Forces 14 118 12 [1,7,11,0,9,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step74044 : Forces 14 118 12 [1,7,0,11,9,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(423,p 0x36d9aa49b290714830941442083c618830c2),(281,p 0x1b6cd524a9283894184a0a34518828c2),(141,p 0x6d9294926420e1c318818c2),(282,p 0x1b54a52442101c318818c2),(422,p 0xc94a50842018c6)] ?_
  decide +kernel

theorem step74045 : Forces 14 118 12 [1,7,0,0,9,4,10,11,6,0,0,3,2] [] Required := by
  refine priced 10001 [(423,p 0x1b6cd5246a90294714a3113c618830c2),(281,p 0x6db354914a40f34518828c2),(141,p 0x36c94a48b1c318818c2),(282,p 0x36a94a4891c318818c2),(422,p 0x64a52818c6)] ?_
  decide +kernel

theorem step74046 : Forces 14 118 12 [1,7,0,0,9,4,10,0,6,11,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x366ad4356932520e290612828f34618830c2),(435,p 0x366ad435692a4a0e250610828f34418820c2),(434,p 0x356b1284091c318818c2)] ?_
  decide +kernel

theorem step74047 : Forces 14 118 12 [1,7,0,0,9,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38893 : Forces 14 118 11 [1,7,0,0,9,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74043⟩, step74044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74045⟩, True.intro⟩, step74046⟩, step74047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38894 : Forces 14 118 11 [1,7,0,0,9,4,0,10,6,0,0,3,2] [] Required := by
  refine priced 9997 [(127,p 0x6db35491aa41528e61272933c618830c2),(254,p 0x6db35491aa41528e612728f34618830c2),(317,p 0x6db35491aa41524e612728f34618830c2),(477,p 0x6ca52888e73091c318818c2),(63,p 0xd94a50f1ce61218c6)] ?_
  decide +kernel

theorem step38895 : Forces 14 118 11 [1,7,0,0,9,4,0,0,6,10,0,3,2] [] Required := by
  refine priced 9999 [(365,p 0x6cd5a86ad26d528e612728f34618830c2),(156,p 0x6cd5a86ad25d528e612728f34618830c2),(208,p 0x6cd5a86ad255524e610728f34418820c2),(104,p 0x6cd5a86ad255324e60e728f34418820c2),(417,p 0x356b2278e73091c318818c2)] ?_
  decide +kernel

theorem step38896 : Forces 14 118 11 [1,7,0,0,9,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20951 : Forces 14 118 10 [1,7,0,0,9,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38891⟩, step38892⟩, True.intro⟩, True.intro⟩, step38893⟩, step38894⟩, True.intro⟩, step38895⟩, step38896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38897 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step74048 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121449 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121450 : Forces 14 118 13 [1,7,10,11,12,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121451 : Forces 14 118 13 [1,7,10,11,0,4,9,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step121452 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121453 : Forces 14 118 13 [1,7,10,11,0,4,9,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74049 : Forces 14 118 12 [1,7,10,11,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121450⟩, True.intro⟩, True.intro⟩, step121451⟩, True.intro⟩, step121452⟩, step121453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74050 : Forces 14 118 12 [1,7,10,0,11,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa497290714830941478e41862083102),(2,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step74051 : Forces 14 118 12 [1,7,10,0,0,4,9,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74052 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step74053 : Forces 14 118 12 [1,7,10,0,0,4,9,0,6,0,11,3,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e25061e68841842082102),(769,p 0x52944c841c6922106),(1539,p 0x14a5084206922106),(769,p 0x529421081a2108)] ?_
  decide +kernel

theorem step38898 : Forces 14 118 11 [1,7,10,0,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74049⟩, step74050⟩, True.intro⟩, True.intro⟩, step74051⟩, True.intro⟩, step74052⟩, step74053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74054 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121454 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121455 : Forces 14 118 13 [1,7,11,10,12,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121456 : Forces 14 118 13 [1,7,11,10,0,4,9,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step121457 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step170751 : Forces 14 118 15 [1,7,11,10,0,4,9,0,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step170752 : Forces 14 118 15 [1,7,11,10,14,4,9,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step170753 : Forces 14 118 15 [1,7,11,10,0,4,9,14,6,0,12,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step170754 : Forces 14 118 15 [1,7,11,10,0,4,9,0,6,14,12,3,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step154843 : Forces 14 118 14 [1,7,11,10,0,4,9,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step170751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170752⟩, True.intro⟩, True.intro⟩, step170753⟩, True.intro⟩, step170754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121458 : Forces 14 118 13 [1,7,11,10,0,4,9,0,6,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step154843
  decide +kernel

theorem step74055 : Forces 14 118 12 [1,7,11,10,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121455⟩, True.intro⟩, True.intro⟩, step121456⟩, True.intro⟩, step121457⟩, step121458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74056 : Forces 14 118 12 [1,7,0,10,11,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step121459 : Forces 14 118 13 [1,7,0,10,0,4,9,11,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121460 : Forces 14 118 13 [1,7,12,10,0,4,9,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step121461 : Forces 14 118 13 [1,7,0,10,12,4,9,11,6,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step121462 : Forces 14 118 13 [1,7,0,10,0,4,9,11,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step121463 : Forces 14 118 13 [1,7,0,10,0,4,9,11,6,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step74057 : Forces 14 118 12 [1,7,0,10,0,4,9,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step121459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121460⟩, True.intro⟩, step121461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121462⟩, step121463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74058 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e290622394834518828c2),(278,p 0x366ad435692a520e290622394834418820c2),(555,p 0x366ad435692a520e25061e394834418820c2)] ?_
  decide +kernel

theorem step121464 : Forces 14 118 13 [1,7,0,10,0,4,9,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step179291 : Forces 14 118 16 [1,7,12,10,0,4,9,0,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step179292 : Forces 14 118 16 [1,7,12,10,15,4,9,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step179293 : Forces 14 118 16 [1,7,12,10,0,4,9,15,6,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step179294 : Forces 14 118 16 [1,7,12,10,0,4,9,0,6,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step170755 : Forces 14 118 15 [1,7,12,10,0,4,9,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179292⟩, True.intro⟩, True.intro⟩, step179293⟩, True.intro⟩, step179294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154844 : Forces 14 118 14 [1,7,12,10,0,4,9,0,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170755
  decide +kernel

theorem step121465 : Forces 14 118 13 [1,7,12,10,0,4,9,0,6,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step154844
  decide +kernel

theorem step121466 : Forces 14 118 13 [1,7,0,10,12,4,9,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step179295 : Forces 14 118 16 [1,7,0,10,0,4,9,12,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179296 : Forces 14 118 16 [1,7,15,10,0,4,9,12,6,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step179297 : Forces 14 118 16 [1,7,0,10,15,4,9,12,6,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step179298 : Forces 14 118 16 [1,7,0,10,0,4,9,12,6,15,11,3,2] [] Required := by
  refine collision 5 9 9 13 31 ?_
  decide +kernel

theorem step170756 : Forces 14 118 15 [1,7,0,10,0,4,9,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179296⟩, True.intro⟩, step179297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154845 : Forces 14 118 14 [1,7,0,10,0,4,9,12,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170756
  decide +kernel

theorem step121467 : Forces 14 118 13 [1,7,0,10,0,4,9,12,6,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step154845
  decide +kernel

theorem step121468 : Forces 14 118 13 [1,7,0,10,0,4,9,0,6,12,11,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74059 : Forces 14 118 12 [1,7,0,10,0,4,9,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step121464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121465⟩, True.intro⟩, step121466⟩, True.intro⟩, True.intro⟩, step121467⟩, True.intro⟩, step121468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38899 : Forces 14 118 11 [1,7,0,10,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74055⟩, True.intro⟩, step74056⟩, True.intro⟩, True.intro⟩, step74057⟩, True.intro⟩, step74058⟩, step74059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74060 : Forces 14 118 12 [1,7,0,0,10,4,9,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74061 : Forces 14 118 12 [1,7,11,0,10,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290714830941478c41862083102),(1333,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step74062 : Forces 14 118 12 [1,7,0,11,10,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step74063 : Forces 14 118 12 [1,7,0,0,10,4,9,11,6,0,0,3,2] [] Required := by
  refine priced 10001 [(423,p 0x1b6cd5246a90294714a3113c618830c2),(281,p 0x6db354914a40f34518828c2),(141,p 0x36c94a48b1c318818c2),(282,p 0x36a94a4891c318818c2),(422,p 0x64a52818c6)] ?_
  decide +kernel

theorem step74064 : Forces 14 118 12 [1,7,0,0,10,4,9,0,6,11,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x366ad435692a520e290612828f34518828c2),(476,p 0x366ad435692a4a0e250610828f34418820c2),(477,p 0x356b1284091c318818c2)] ?_
  decide +kernel

theorem step74065 : Forces 14 118 12 [1,7,0,0,10,4,9,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38900 : Forces 14 118 11 [1,7,0,0,10,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74061⟩, step74062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74063⟩, True.intro⟩, step74064⟩, step74065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74066 : Forces 14 118 12 [1,7,0,0,0,4,9,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step74067 : Forces 14 118 12 [1,7,11,0,0,4,9,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step74068 : Forces 14 118 12 [1,7,0,11,0,4,9,10,6,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa48d5205a8e29462649483c618830c2),(1053,p 0xdb6529229481e314824418820c2),(351,p 0x6d729491e314824318818c2)] ?_
  decide +kernel

theorem step74069 : Forces 14 118 12 [1,7,0,0,11,4,9,10,6,0,0,3,2] [] Required := by
  refine priced 10002 [(152,p 0x1b6cd5245a90294714a3113c618828c2),(303,p 0xdb65a92294814a38f24418820c2),(757,p 0x6db294914a40d24418820c2),(606,p 0x36a94a4891c318818c2)] ?_
  decide +kernel

theorem step74070 : Forces 14 118 12 [1,7,0,0,0,4,9,10,6,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step74071 : Forces 14 118 12 [1,7,0,0,0,4,9,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step38901 : Forces 14 118 11 [1,7,0,0,0,4,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step74066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74067⟩, step74068⟩, step74069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74070⟩, step74071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38902 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step38903 : Forces 14 118 11 [1,7,0,0,0,4,9,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20952 : Forces 14 118 10 [1,7,0,0,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step38897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38898⟩, step38899⟩, step38900⟩, True.intro⟩, True.intro⟩, step38901⟩, True.intro⟩, step38902⟩, step38903⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
