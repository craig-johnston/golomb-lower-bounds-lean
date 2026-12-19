import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21216 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step75410 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step75411 : Forces 14 118 12 [1,7,9,11,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6aa64a0e21061e3148),(1,p 0xdaeaa64a0e21061e3148),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step75412 : Forces 14 118 12 [1,7,9,0,11,6,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step75413 : Forces 14 118 12 [1,7,9,0,0,6,4,11,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5d52529162108)] ?_
  decide +kernel

theorem step123000 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step123001 : Forces 14 118 13 [1,7,9,12,0,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa495290714831320a40e51872883942),(527,p 0x6db2949264a0e21061e3148),(1052,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step123002 : Forces 14 118 13 [1,7,9,0,12,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(606,p 0x36d9aa495290714830941478e41862083102),(152,p 0x1b54a52499083884182108),(1363,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step123003 : Forces 14 118 13 [1,7,9,0,0,6,4,12,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155646 : Forces 14 118 14 [1,7,9,0,0,6,4,0,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171244 : Forces 14 118 15 [1,7,9,13,0,6,4,0,11,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171245 : Forces 14 118 15 [1,7,9,13,14,6,4,0,11,12,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step171246 : Forces 14 118 15 [1,7,9,13,0,6,4,14,11,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step171247 : Forces 14 118 15 [1,7,9,13,0,6,4,0,11,12,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155647 : Forces 14 118 14 [1,7,9,13,0,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step171244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171245⟩, True.intro⟩, True.intro⟩, step171246⟩, True.intro⟩, True.intro⟩, step171247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155648 : Forces 14 118 14 [1,7,9,0,13,6,4,0,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155649 : Forces 14 118 14 [1,7,9,0,0,6,4,13,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step155650 : Forces 14 118 14 [1,7,9,0,0,6,4,0,11,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step123004 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155647⟩, step155648⟩, True.intro⟩, True.intro⟩, step155649⟩, True.intro⟩, True.intro⟩, step155650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123005 : Forces 14 118 13 [1,7,9,0,0,6,4,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75414 : Forces 14 118 12 [1,7,9,0,0,6,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123001⟩, step123002⟩, True.intro⟩, True.intro⟩, step123003⟩, True.intro⟩, step123004⟩, step123005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123006 : Forces 14 118 13 [1,7,9,0,0,6,4,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step123007 : Forces 14 118 13 [1,7,9,12,0,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab51554941c4a0c3c72902946),(834,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step123008 : Forces 14 118 13 [1,7,9,0,12,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46d5290712830841478e41852082902),(833,p 0xd5acaa2420e2106122106)] ?_
  decide +kernel

theorem step123009 : Forces 14 118 13 [1,7,9,0,0,6,4,12,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155651 : Forces 14 118 14 [1,7,9,0,0,6,4,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171248 : Forces 14 118 15 [1,7,9,13,0,6,4,0,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171249 : Forces 14 118 15 [1,7,9,13,14,6,4,0,12,11,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step171250 : Forces 14 118 15 [1,7,9,13,0,6,4,14,12,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step171251 : Forces 14 118 15 [1,7,9,13,0,6,4,0,12,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155652 : Forces 14 118 14 [1,7,9,13,0,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step171248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171249⟩, True.intro⟩, True.intro⟩, step171250⟩, True.intro⟩, True.intro⟩, step171251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155653 : Forces 14 118 14 [1,7,9,0,13,6,4,0,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155654 : Forces 14 118 14 [1,7,9,0,0,6,4,13,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step155655 : Forces 14 118 14 [1,7,9,0,0,6,4,0,12,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step123010 : Forces 14 118 13 [1,7,9,0,0,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155652⟩, step155653⟩, True.intro⟩, True.intro⟩, step155654⟩, True.intro⟩, True.intro⟩, step155655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123011 : Forces 14 118 13 [1,7,9,0,0,6,4,0,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75415 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123007⟩, step123008⟩, True.intro⟩, True.intro⟩, step123009⟩, step123010⟩, True.intro⟩, step123011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75416 : Forces 14 118 12 [1,7,9,0,0,6,4,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39491 : Forces 14 118 11 [1,7,9,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75411⟩, step75412⟩, True.intro⟩, True.intro⟩, step75413⟩, step75414⟩, step75415⟩, step75416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21217 : Forces 14 118 10 [1,7,9,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step39491
  decide +kernel

theorem step21218 : Forces 14 118 10 [1,7,0,9,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step21219 : Forces 14 118 10 [1,7,0,0,9,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0xdb6daa520e290612828f3c518828c2),(555,p 0x6db553250710830d24318818c2),(556,p 0x36aaa890838b1c318818c2)] ?_
  decide +kernel

theorem step21220 : Forces 14 118 10 [1,7,0,0,0,6,4,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0xdb6b94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44d24418820c2),(488,p 0x6db54a4a04a4e3cd24418820c2),(487,p 0x6d75494a04a4e3cb24318818c2),(244,p 0x195494a459218c6)] ?_
  decide +kernel

theorem step75417 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step123012 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step155656 : Forces 14 118 14 [1,7,11,12,0,6,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155657 : Forces 14 118 14 [1,7,11,12,13,6,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155658 : Forces 14 118 14 [1,7,11,12,0,6,4,13,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step171252 : Forces 14 118 15 [1,7,11,12,0,6,4,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171253 : Forces 14 118 15 [1,7,11,12,14,6,4,0,9,13,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171254 : Forces 14 118 15 [1,7,11,12,0,6,4,14,9,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step171255 : Forces 14 118 15 [1,7,11,12,0,6,4,0,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155659 : Forces 14 118 14 [1,7,11,12,0,6,4,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step171252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171253⟩, True.intro⟩, True.intro⟩, step171254⟩, True.intro⟩, True.intro⟩, step171255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155660 : Forces 14 118 14 [1,7,11,12,0,6,4,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123013 : Forces 14 118 13 [1,7,11,12,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155657⟩, True.intro⟩, True.intro⟩, step155658⟩, True.intro⟩, step155659⟩, step155660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123014 : Forces 14 118 13 [1,7,11,0,12,6,4,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123015 : Forces 14 118 13 [1,7,11,0,0,6,4,12,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step155661 : Forces 14 118 14 [1,7,11,0,0,6,4,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171256 : Forces 14 118 15 [1,7,11,13,0,6,4,0,9,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171257 : Forces 14 118 15 [1,7,11,13,14,6,4,0,9,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step171258 : Forces 14 118 15 [1,7,11,13,0,6,4,14,9,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171259 : Forces 14 118 15 [1,7,11,13,0,6,4,0,9,12,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155662 : Forces 14 118 14 [1,7,11,13,0,6,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step171256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171257⟩, True.intro⟩, True.intro⟩, step171258⟩, True.intro⟩, True.intro⟩, step171259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155663 : Forces 14 118 14 [1,7,11,0,13,6,4,0,9,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step155664 : Forces 14 118 14 [1,7,11,0,0,6,4,13,9,12,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xd5ac7922106)] ?_
  decide +kernel

theorem step155665 : Forces 14 118 14 [1,7,11,0,0,6,4,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123016 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step155661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155662⟩, step155663⟩, True.intro⟩, True.intro⟩, step155664⟩, True.intro⟩, True.intro⟩, step155665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123017 : Forces 14 118 13 [1,7,11,0,0,6,4,0,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step75418 : Forces 14 118 12 [1,7,11,0,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123013⟩, step123014⟩, True.intro⟩, True.intro⟩, step123015⟩, True.intro⟩, step123016⟩, step123017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123018 : Forces 14 118 13 [1,7,0,11,0,6,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155666 : Forces 14 118 14 [1,7,12,11,0,6,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155667 : Forces 14 118 14 [1,7,12,11,13,6,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155668 : Forces 14 118 14 [1,7,12,11,0,6,4,13,9,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step171260 : Forces 14 118 15 [1,7,12,11,0,6,4,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171261 : Forces 14 118 15 [1,7,12,11,14,6,4,0,9,13,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step171262 : Forces 14 118 15 [1,7,12,11,0,6,4,14,9,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step171263 : Forces 14 118 15 [1,7,12,11,0,6,4,0,9,13,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155669 : Forces 14 118 14 [1,7,12,11,0,6,4,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step171260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171261⟩, True.intro⟩, True.intro⟩, step171262⟩, True.intro⟩, True.intro⟩, step171263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155670 : Forces 14 118 14 [1,7,12,11,0,6,4,0,9,0,13,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step123019 : Forces 14 118 13 [1,7,12,11,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155667⟩, True.intro⟩, True.intro⟩, step155668⟩, True.intro⟩, step155669⟩, step155670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123020 : Forces 14 118 13 [1,7,0,11,12,6,4,0,9,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x36d9aa495290712830941442083c618830c2),(2,p 0x1b6cd524a928389418420a2c418820c2),(1,p 0x1b6cb5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step123021 : Forces 14 118 13 [1,7,0,11,0,6,4,12,9,0,0,3,2] [] Required := by
  refine priced 9998 [(66,p 0x36d9aa48a520528e29462641483c618830c2),(662,p 0xdb65a92294822394824418820c2),(729,p 0xdb6529229481e314824418820c2),(132,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step123022 : Forces 14 118 13 [1,7,0,11,0,6,4,0,9,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step123023 : Forces 14 118 13 [1,7,0,11,0,6,4,0,9,0,12,3,2] [] Required := by
  refine priced 10003 [(270,p 0x1b35492a4a0e25061e39482c418820c2),(271,p 0x1b3549264a0e25061e394824418820c2),(1081,p 0x1b2949264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step75419 : Forces 14 118 12 [1,7,0,11,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123019⟩, True.intro⟩, step123020⟩, True.intro⟩, True.intro⟩, step123021⟩, True.intro⟩, step123022⟩, step123023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123024 : Forces 14 118 13 [1,7,0,0,11,6,4,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step123025 : Forces 14 118 13 [1,7,12,0,11,6,4,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x36d9aa495290714830941478e41852082902),(371,p 0x36d9aa495290712830941478e41852082902),(1111,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step123026 : Forces 14 118 13 [1,7,0,12,11,6,4,0,9,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x36d9aa495290712830941442083c618830c2),(2,p 0x1b6cd524a928389418420a2c418820c2),(1,p 0x1b6cb5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step123027 : Forces 14 118 13 [1,7,0,0,11,6,4,12,9,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step123028 : Forces 14 118 13 [1,7,0,0,11,6,4,0,9,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step123029 : Forces 14 118 13 [1,7,0,0,11,6,4,0,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75420 : Forces 14 118 12 [1,7,0,0,11,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step123024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123025⟩, step123026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123027⟩, True.intro⟩, step123028⟩, step123029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75421 : Forces 14 118 12 [1,7,0,0,0,6,4,11,9,0,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x6db354916a40a51c528c4d13c618828c2),(303,p 0x36d96a48a520528e44f24418820c2),(757,p 0x1b6ca52452903cd24418820c2),(606,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step75422 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad254a41c4a0c44f3c518828c2),(833,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step75423 : Forces 14 118 12 [1,7,0,0,0,6,4,0,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842059218c6)] ?_
  decide +kernel

theorem step39492 : Forces 14 118 11 [1,7,0,0,0,6,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step75417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75418⟩, step75419⟩, step75420⟩, True.intro⟩, True.intro⟩, step75421⟩, True.intro⟩, step75422⟩, step75423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21221 : Forces 14 118 10 [1,7,0,0,0,6,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step39492
  decide +kernel

theorem step75424 : Forces 14 118 12 [1,7,0,0,0,6,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step123030 : Forces 14 118 13 [1,7,11,0,0,6,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step155671 : Forces 14 118 14 [1,7,11,12,0,6,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step155672 : Forces 14 118 14 [1,7,11,12,13,6,4,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155673 : Forces 14 118 14 [1,7,11,12,0,6,4,13,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step171264 : Forces 14 118 15 [1,7,11,12,0,6,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171265 : Forces 14 118 15 [1,7,11,12,14,6,4,0,13,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171266 : Forces 14 118 15 [1,7,11,12,0,6,4,14,13,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step171267 : Forces 14 118 15 [1,7,11,12,0,6,4,0,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155674 : Forces 14 118 14 [1,7,11,12,0,6,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step171264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171265⟩, True.intro⟩, True.intro⟩, step171266⟩, True.intro⟩, True.intro⟩, step171267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155675 : Forces 14 118 14 [1,7,11,12,0,6,4,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123031 : Forces 14 118 13 [1,7,11,12,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155672⟩, True.intro⟩, True.intro⟩, step155673⟩, step155674⟩, True.intro⟩, step155675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123032 : Forces 14 118 13 [1,7,11,0,12,6,4,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step123033 : Forces 14 118 13 [1,7,11,0,0,6,4,12,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step155676 : Forces 14 118 14 [1,7,11,0,0,6,4,0,12,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step171268 : Forces 14 118 15 [1,7,11,13,0,6,4,0,12,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171269 : Forces 14 118 15 [1,7,11,13,14,6,4,0,12,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step171270 : Forces 14 118 15 [1,7,11,13,0,6,4,14,12,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171271 : Forces 14 118 15 [1,7,11,13,0,6,4,0,12,9,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step155677 : Forces 14 118 14 [1,7,11,13,0,6,4,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step171268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171269⟩, True.intro⟩, True.intro⟩, step171270⟩, True.intro⟩, True.intro⟩, step171271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155678 : Forces 14 118 14 [1,7,11,0,13,6,4,0,12,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step155679 : Forces 14 118 14 [1,7,11,0,0,6,4,13,12,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692278a41842082102),(1,p 0x366ad42d692278a41842082102)] ?_
  decide +kernel

theorem step155680 : Forces 14 118 14 [1,7,11,0,0,6,4,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123034 : Forces 14 118 13 [1,7,11,0,0,6,4,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step155676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155677⟩, step155678⟩, True.intro⟩, True.intro⟩, step155679⟩, True.intro⟩, True.intro⟩, step155680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123035 : Forces 14 118 13 [1,7,11,0,0,6,4,0,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step75425 : Forces 14 118 12 [1,7,11,0,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123031⟩, step123032⟩, True.intro⟩, True.intro⟩, step123033⟩, step123034⟩, True.intro⟩, step123035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123036 : Forces 14 118 13 [1,7,0,11,0,6,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155681 : Forces 14 118 14 [1,7,12,11,0,6,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step155682 : Forces 14 118 14 [1,7,12,11,13,6,4,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155683 : Forces 14 118 14 [1,7,12,11,0,6,4,13,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step171272 : Forces 14 118 15 [1,7,12,11,0,6,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step171273 : Forces 14 118 15 [1,7,12,11,14,6,4,0,13,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step171274 : Forces 14 118 15 [1,7,12,11,0,6,4,14,13,9,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step171275 : Forces 14 118 15 [1,7,12,11,0,6,4,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155684 : Forces 14 118 14 [1,7,12,11,0,6,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step171272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171273⟩, True.intro⟩, True.intro⟩, step171274⟩, True.intro⟩, True.intro⟩, step171275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155685 : Forces 14 118 14 [1,7,12,11,0,6,4,0,0,9,13,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xaaa4a0e21061e3148),(667,p 0xaa2420e21061e3148)] ?_
  decide +kernel

theorem step123037 : Forces 14 118 13 [1,7,12,11,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155682⟩, True.intro⟩, True.intro⟩, step155683⟩, step155684⟩, True.intro⟩, step155685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123038 : Forces 14 118 13 [1,7,0,11,12,6,4,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(427,p 0x366ad46d5290714830941442083c518828c2),(86,p 0x1b356a36a948389418420a2c418820c2),(85,p 0x1b356a2ea928389418420a2c418820c2),(684,p 0xd9ab5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step123039 : Forces 14 118 13 [1,7,0,11,0,6,4,12,0,9,0,3,2] [] Required := by
  refine priced 4999 [(128,p 0x366ad46ca4a0524e29262239482c418820c2),(385,p 0x366ad454a4a04a4e252622394824418820c2),(256,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step123040 : Forces 14 118 13 [1,7,0,11,0,6,4,0,12,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step123041 : Forces 14 118 13 [1,7,0,11,0,6,4,0,0,9,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0xdaa520e250622394824418820c2),(476,p 0xbaa4a0e21061e394824418820c2),(238,p 0xba6420e21061e394824418820c2),(477,p 0xaa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step75426 : Forces 14 118 12 [1,7,0,11,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123037⟩, True.intro⟩, step123038⟩, True.intro⟩, True.intro⟩, step123039⟩, step123040⟩, True.intro⟩, step123041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123042 : Forces 14 118 13 [1,7,0,0,11,6,4,0,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step155686 : Forces 14 118 14 [1,7,12,0,11,6,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step155687 : Forces 14 118 14 [1,7,12,13,11,6,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a36a948389418420a),(715,p 0xd98b5154c941c420c)] ?_
  decide +kernel

theorem step155688 : Forces 14 118 14 [1,7,12,0,11,6,4,13,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step171276 : Forces 14 118 15 [1,7,12,0,11,6,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171277 : Forces 14 118 15 [1,7,12,14,11,6,4,0,13,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step171278 : Forces 14 118 15 [1,7,12,0,11,6,4,14,13,9,0,3,2] [] Required := by
  refine priced 9999 [(1176,p 0xd9ab50b5a478a41842082102),(589,p 0xd5ac2108)] ?_
  decide +kernel

theorem step171279 : Forces 14 118 15 [1,7,12,0,11,6,4,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155689 : Forces 14 118 14 [1,7,12,0,11,6,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step171276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171278⟩, True.intro⟩, True.intro⟩, step171279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155690 : Forces 14 118 14 [1,7,12,0,11,6,4,0,0,9,13,3,2] [] Required := by
  refine priced 3 [(1,p 0xaa2420e2106162106)] ?_
  decide +kernel

theorem step123043 : Forces 14 118 13 [1,7,12,0,11,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155688⟩, step155689⟩, True.intro⟩, step155690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123044 : Forces 14 118 13 [1,7,0,12,11,6,4,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(427,p 0x366ad46d5290714830941442083c518828c2),(86,p 0x1b356a36a948389418420a2c418820c2),(85,p 0x1b356a2ea928389418420a2c418820c2),(684,p 0xd9ab5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step123045 : Forces 14 118 13 [1,7,0,0,11,6,4,12,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1364,p 0x1b356a2a5250252712930f24418820c2),(454,p 0x6cb5a8a9294091c318818c2),(455,p 0x94a418c6)] ?_
  decide +kernel

theorem step123046 : Forces 14 118 13 [1,7,0,0,11,6,4,0,12,9,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step123047 : Forces 14 118 13 [1,7,0,0,11,6,4,0,0,9,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75427 : Forces 14 118 12 [1,7,0,0,11,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step123042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123043⟩, step123044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123045⟩, step123046⟩, True.intro⟩, step123047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75428 : Forces 14 118 12 [1,7,0,0,0,6,4,11,0,9,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(526,p 0x6cd5a8b94940a49c4a4c44f24418820c2),(264,p 0x6cd5a8a94940949c4a4c44f24418820c2),(263,p 0x366ad454a4a04a4e3cd24418820c2),(263,p 0x1b316a2a4a503cb24318818c2)] ?_
  decide +kernel

theorem step75429 : Forces 14 118 12 [1,7,0,0,0,6,4,0,11,9,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad254a41c4a0c44f3c518828c2),(833,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step75430 : Forces 14 118 12 [1,7,0,0,0,6,4,0,0,9,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0x1b54941c4a0c44f2c418820c2),(140,p 0x1b54941c420c3cf24418820c2),(282,p 0x1754941c420c3cd24418820c2),(282,p 0x1554941c420c3cd24418820c2),(141,p 0x154c941c420c3cd24418820c2),(281,p 0x154c841c420c3cd24318818c2),(282,p 0xaa2420e3c91c318818c2)] ?_
  decide +kernel

theorem step39493 : Forces 14 118 11 [1,7,0,0,0,6,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step75424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75425⟩, step75426⟩, step75427⟩, True.intro⟩, True.intro⟩, step75428⟩, step75429⟩, True.intro⟩, step75430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21222 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step39493
  decide +kernel

theorem step21223 : Forces 14 118 10 [1,7,0,0,0,6,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6db4c941c4a0c44f2c418820c2),(385,p 0x6d74c941c420c3cd24418820c2),(384,p 0x2a9a2420e3491c318818c2),(770,p 0x55344841c59218c6),(384,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step11319 : Forces 14 118 9 [1,7,0,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21217⟩, step21218⟩, step21219⟩, True.intro⟩, True.intro⟩, step21220⟩, step21221⟩, step21222⟩, step21223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4793 : Forces 14 118 8 [1,7,0,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11319
  decide +kernel

end Pure14L118
