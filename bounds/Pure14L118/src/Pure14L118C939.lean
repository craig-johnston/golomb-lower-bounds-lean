import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11729 : Forces 14 118 9 [1,0,0,0,0,7,6,0,4,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40734 : Forces 14 118 11 [1,8,0,0,0,7,6,0,4,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step78280 : Forces 14 118 12 [1,8,10,0,0,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126279 : Forces 14 118 13 [1,8,10,11,0,7,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126280 : Forces 14 118 13 [1,8,10,11,12,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126281 : Forces 14 118 13 [1,8,10,11,0,7,6,12,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step126282 : Forces 14 118 13 [1,8,10,11,0,7,6,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step172259 : Forces 14 118 15 [1,8,10,11,0,7,6,0,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172260 : Forces 14 118 15 [1,8,10,11,14,7,6,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step172261 : Forces 14 118 15 [1,8,10,11,0,7,6,14,4,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step172262 : Forces 14 118 15 [1,8,10,11,0,7,6,0,4,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step157450 : Forces 14 118 14 [1,8,10,11,0,7,6,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172260⟩, True.intro⟩, True.intro⟩, step172261⟩, True.intro⟩, step172262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126283 : Forces 14 118 13 [1,8,10,11,0,7,6,0,4,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step157450
  decide +kernel

theorem step78281 : Forces 14 118 12 [1,8,10,11,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126280⟩, True.intro⟩, True.intro⟩, step126281⟩, True.intro⟩, step126282⟩, step126283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78282 : Forces 14 118 12 [1,8,10,0,11,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step78283 : Forces 14 118 12 [1,8,10,0,0,7,6,11,4,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xdaa529229481e58841842082102),(2666,p 0x1b54a5246922106),(1334,p 0x152949162108)] ?_
  decide +kernel

theorem step78284 : Forces 14 118 12 [1,8,10,0,0,7,6,0,4,11,0,3,2] [] Required := by
  refine priced 4999 [(86,p 0x366ad435692e520e29062678c41852082902),(259,p 0x366ad435692e520e25062278c41852082902),(172,p 0x366ad435692a520e25061e68a41842082102)] ?_
  decide +kernel

theorem step126284 : Forces 14 118 13 [1,8,10,0,0,7,6,0,4,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step126285 : Forces 14 118 13 [1,8,10,12,0,7,6,0,4,0,11,3,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72902946),(1539,p 0x2a52924c841c314a),(1538,p 0x294a)] ?_
  decide +kernel

theorem step126286 : Forces 14 118 13 [1,8,10,0,12,7,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126287 : Forces 14 118 13 [1,8,10,0,0,7,6,12,4,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step126288 : Forces 14 118 13 [1,8,10,0,0,7,6,0,4,12,11,3,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step78285 : Forces 14 118 12 [1,8,10,0,0,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step126284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126285⟩, step126286⟩, True.intro⟩, True.intro⟩, step126287⟩, True.intro⟩, step126288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40735 : Forces 14 118 11 [1,8,10,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78281⟩, step78282⟩, True.intro⟩, True.intro⟩, step78283⟩, True.intro⟩, step78284⟩, step78285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78286 : Forces 14 118 12 [1,8,0,10,0,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step126289 : Forces 14 118 13 [1,8,11,10,0,7,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126290 : Forces 14 118 13 [1,8,11,10,12,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step126291 : Forces 14 118 13 [1,8,11,10,0,7,6,12,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step126292 : Forces 14 118 13 [1,8,11,10,0,7,6,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step172263 : Forces 14 118 15 [1,8,11,10,0,7,6,0,4,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step172264 : Forces 14 118 15 [1,8,11,10,14,7,6,0,4,0,12,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step172265 : Forces 14 118 15 [1,8,11,10,0,7,6,14,4,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step172266 : Forces 14 118 15 [1,8,11,10,0,7,6,0,4,14,12,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step157451 : Forces 14 118 14 [1,8,11,10,0,7,6,0,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step172263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172264⟩, True.intro⟩, True.intro⟩, step172265⟩, True.intro⟩, step172266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126293 : Forces 14 118 13 [1,8,11,10,0,7,6,0,4,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step157451
  decide +kernel

theorem step78287 : Forces 14 118 12 [1,8,11,10,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126290⟩, True.intro⟩, True.intro⟩, step126291⟩, True.intro⟩, step126292⟩, step126293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78288 : Forces 14 118 12 [1,8,0,10,11,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cd524b9483894184a0a34518828c2),(1,p 0x1b6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step78289 : Forces 14 118 12 [1,8,0,10,0,7,6,11,4,0,0,3,2] [] Required := by
  refine priced 10006 [(233,p 0x36d9aa48d5206a8e29462649483c618830c2),(465,p 0x1b6cc524529029471e39482c418820c2),(930,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step78290 : Forces 14 118 12 [1,8,0,10,0,7,6,0,4,11,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78291 : Forces 14 118 12 [1,8,0,10,0,7,6,0,4,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step40736 : Forces 14 118 11 [1,8,0,10,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78287⟩, True.intro⟩, step78288⟩, True.intro⟩, True.intro⟩, step78289⟩, True.intro⟩, step78290⟩, step78291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40737 : Forces 14 118 11 [1,8,0,0,10,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10002 [(758,p 0x6db35492a520e250612828f34518828c2),(151,p 0x6db35492a520e250612828f2c418820c2),(455,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step40738 : Forces 14 118 11 [1,8,0,0,0,7,6,10,4,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x6db35491aa40a51c528c4cf34518828c2),(285,p 0x6db354918a40a51c528c4cf2c518828c2),(1143,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step40739 : Forces 14 118 11 [1,8,0,0,0,7,6,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40740 : Forces 14 118 11 [1,8,0,0,0,7,6,0,4,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21783 : Forces 14 118 10 [1,8,0,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step40734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40735⟩, step40736⟩, step40737⟩, True.intro⟩, True.intro⟩, step40738⟩, True.intro⟩, step40739⟩, step40740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11730 : Forces 14 118 9 [1,8,0,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21783
  decide +kernel

theorem step21784 : Forces 14 118 10 [1,0,8,0,0,7,6,0,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78292 : Forces 14 118 12 [1,9,8,0,0,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step126294 : Forces 14 118 13 [1,9,8,11,0,7,6,0,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step126295 : Forces 14 118 13 [1,9,8,11,12,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step126296 : Forces 14 118 13 [1,9,8,11,0,7,6,12,4,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step126297 : Forces 14 118 13 [1,9,8,11,0,7,6,0,4,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab49529071483111ca40c51852882942),(555,p 0x6cd5a86ad254a41c4a0c3c72902946)] ?_
  decide +kernel

theorem step126298 : Forces 14 118 13 [1,9,8,11,0,7,6,0,4,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step78293 : Forces 14 118 12 [1,9,8,11,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126295⟩, True.intro⟩, True.intro⟩, step126296⟩, True.intro⟩, step126297⟩, step126298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78294 : Forces 14 118 12 [1,9,8,0,11,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step78295 : Forces 14 118 12 [1,9,8,0,0,7,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step78296 : Forces 14 118 12 [1,9,8,0,0,7,6,0,4,11,0,3,2] [] Required := by
  refine priced 4999 [(86,p 0x366ad435692e520e29062678c41852082902),(259,p 0x366ad435692e520e25062278c41852082902),(172,p 0x366ad435692a520e25061e68a41842082102)] ?_
  decide +kernel

theorem step78297 : Forces 14 118 12 [1,9,8,0,0,7,6,0,4,0,11,3,2] [] Required := by
  refine priced 10002 [(667,p 0x1b35492a4a0e25061e68a41842082102),(1333,p 0x2a52924c841c6922106),(1333,p 0x14a5084206922106)] ?_
  decide +kernel

theorem step40741 : Forces 14 118 11 [1,9,8,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78293⟩, step78294⟩, True.intro⟩, True.intro⟩, step78295⟩, True.intro⟩, step78296⟩, step78297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21785 : Forces 14 118 10 [1,9,8,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40741
  decide +kernel

theorem step21786 : Forces 14 118 10 [1,0,8,9,0,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 9998 [(233,p 0x6db35492e520e25062239481ca3162882),(232,p 0x6db35492a520e250622394818a3162882),(465,p 0x6db35492a4a0e25061e314814a3122082),(465,p 0x36a94a493250710830f14a4122082)] ?_
  decide +kernel

theorem step21787 : Forces 14 118 10 [1,0,8,0,9,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21788 : Forces 14 118 10 [1,0,8,0,0,7,6,9,4,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step21789 : Forces 14 118 10 [1,0,8,0,0,7,6,0,4,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step21790 : Forces 14 118 10 [1,0,8,0,0,7,6,0,4,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11731 : Forces 14 118 9 [1,0,8,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21785⟩, True.intro⟩, step21786⟩, step21787⟩, True.intro⟩, True.intro⟩, step21788⟩, True.intro⟩, step21789⟩, step21790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11732 : Forces 14 118 9 [1,0,0,8,0,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11733 : Forces 14 118 9 [1,0,0,0,8,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xdb66a9254a41c4a0c25051e6962882),(527,p 0xdb66a9254941c4a0c25051e5922082),(526,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11734 : Forces 14 118 9 [1,0,0,0,0,7,6,8,4,0,0,3,2] [] Required := by
  refine priced 9999 [(76,p 0x6db354918a40a51c99e69a3082),(382,p 0x6db354916a40a51c99e6962882),(76,p 0x36d9aa48a52079e6962882),(229,p 0x36d9aa48a52079a5922082),(153,p 0x36d98a48a52079a5922082),(382,p 0x1b54a52469648e1882),(76,p 0x1b54a52469248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step11735 : Forces 14 118 9 [1,0,0,0,0,7,6,0,4,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11736 : Forces 14 118 9 [1,0,0,0,0,7,6,0,4,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4934 : Forces 14 118 8 [1,0,0,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step11729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11730⟩, step11731⟩, step11732⟩, step11733⟩, True.intro⟩, True.intro⟩, step11734⟩, True.intro⟩, step11735⟩, step11736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4935 : Forces 14 118 8 [1,0,0,0,0,0,6,7,4,0,0,3,2] [] Required := by
  refine priced 10002 [(58,p 0x1b6cd5246a9035472aaa689e3882),(410,p 0x1b6cd5246a9035472a9a26962882),(731,p 0x6d529492269648e1882),(263,p 0x6d529491e59248e1882),(994,p 0x59238a1082),(29,p 0x10840a1082)] ?_
  decide +kernel

theorem step4936 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,7,0,3,2] [] Required := by
  refine priced 10002 [(283,p 0x1b356a1ab49729072a89e6962882),(377,p 0x1b356a1ab49729072689e6962882),(283,p 0x1b356a1ab49529072689e5922082),(95,p 0x1b356a1ab4952507227964922082),(47,p 0x3c529438a1082)] ?_
  decide +kernel

theorem step4937 : Forces 14 118 8 [1,0,0,0,0,0,6,0,4,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0xd9aa49529072689e5962882),(454,p 0xd9aa49525072679a5922082),(455,p 0xb94a49325071e79648e1882),(909,p 0x21081a59238a1082)] ?_
  decide +kernel

theorem step4938 : Forces 14 118 8 [1,0,0,0,0,0,0,6,4,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520aa689e6962882),(2,p 0x36d94a48a5209a279a4922082),(2,p 0x6ca52889e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21791 : Forces 14 118 10 [1,7,0,0,0,0,0,6,4,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step21792 : Forces 14 118 10 [1,7,9,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xdb66a9235482a9a678c41862083102),(417,p 0xdb66a9235482a9a668c41852082902),(208,p 0xdaa529229482689a58841842082102),(105,p 0x6d529492679a58841842082102),(520,p 0x1b54a52499e6962106),(417,p 0x318c)] ?_
  decide +kernel

theorem step78298 : Forces 14 118 12 [1,7,0,9,0,0,0,6,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step78299 : Forces 14 118 12 [1,7,11,9,0,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 4999 [(185,p 0x6db35491aa4154d118a40c51852882942),(741,p 0xdaa529229482679a2948),(185,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step78300 : Forces 14 118 12 [1,7,0,9,11,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x6db35491aa4154c9314418834618830c2),(371,p 0x6db35491aa4154c9314398834518828c2),(370,p 0x1b294a26318c24318818c2),(370,p 0x3c631818c6)] ?_
  decide +kernel

theorem step126299 : Forces 14 118 13 [1,7,0,9,0,11,0,6,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157452 : Forces 14 118 14 [1,7,12,9,0,11,0,6,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172267 : Forces 14 118 15 [1,7,12,9,13,11,0,6,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172268 : Forces 14 118 15 [1,7,12,9,13,11,14,6,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step172269 : Forces 14 118 15 [1,7,12,9,13,11,0,6,4,14,0,3,2] [] Required := by
  refine collision 4 6 7 10 24 ?_
  decide +kernel

theorem step172270 : Forces 14 118 15 [1,7,12,9,13,11,0,6,4,0,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step157453 : Forces 14 118 14 [1,7,12,9,13,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172268⟩, True.intro⟩, True.intro⟩, step172269⟩, step172270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157454 : Forces 14 118 14 [1,7,12,9,0,11,13,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157455 : Forces 14 118 14 [1,7,12,9,0,11,0,6,4,13,0,3,2] [] Required := by
  refine priced 5001 [(184,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(147,p 0x1b356a1ab48d5a0a92731118a40c51852882942),(257,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step172271 : Forces 14 118 15 [1,7,12,9,0,11,0,6,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step180154 : Forces 14 118 16 [1,7,12,9,14,11,0,6,4,0,13,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step180155 : Forces 14 118 16 [1,7,12,9,14,11,15,6,4,0,13,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step180156 : Forces 14 118 16 [1,7,12,9,14,11,0,6,4,15,13,3,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step172272 : Forces 14 118 15 [1,7,12,9,14,11,0,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step180154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180155⟩, True.intro⟩, True.intro⟩, step180156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172273 : Forces 14 118 15 [1,7,12,9,0,11,14,6,4,0,13,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step172274 : Forces 14 118 15 [1,7,12,9,0,11,0,6,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157456 : Forces 14 118 14 [1,7,12,9,0,11,0,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172272⟩, True.intro⟩, step172273⟩, True.intro⟩, True.intro⟩, step172274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126300 : Forces 14 118 13 [1,7,12,9,0,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157453⟩, True.intro⟩, step157454⟩, True.intro⟩, True.intro⟩, step157455⟩, step157456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126301 : Forces 14 118 13 [1,7,0,9,12,11,0,6,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126302 : Forces 14 118 13 [1,7,0,9,0,11,12,6,4,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa48d520528e294626414834518828c2),(370,p 0xdaa529229481a294824418820c2),(555,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step126303 : Forces 14 118 13 [1,7,0,9,0,11,0,6,4,12,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad435691ab41528e626414834518828c2),(166,p 0x366ad435691ab41524e61e31482c418820c2)] ?_
  decide +kernel

theorem step126304 : Forces 14 118 13 [1,7,0,9,0,11,0,6,4,0,12,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa41524e626394834518828c2),(333,p 0x17294914a41320e61a294824418820c2),(1000,p 0xe738529418c6)] ?_
  decide +kernel

theorem step78301 : Forces 14 118 12 [1,7,0,9,0,11,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126300⟩, True.intro⟩, step126301⟩, True.intro⟩, step126302⟩, True.intro⟩, True.intro⟩, step126303⟩, step126304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78302 : Forces 14 118 12 [1,7,0,9,0,0,11,6,4,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x6db35491aa40a51c9a6394834518828c2),(208,p 0x36a94a48a52089a294824418820c2),(625,p 0x1b54a52479a294824318818c2)] ?_
  decide +kernel

theorem step78303 : Forces 14 118 12 [1,7,0,9,0,0,0,6,4,11,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0x6cd5a86ad235682eaa2394834518828c2),(566,p 0x6cd5a86ad22d682a9a2394834518828c2),(188,p 0x6cd5a86ad22d682a9a231482c518828c2),(378,p 0x3c631818c6)] ?_
  decide +kernel

theorem step78304 : Forces 14 118 12 [1,7,0,9,0,0,0,6,4,0,11,3,2] [] Required := by
  refine priced 13 [(1,p 0x366a9235482a9a6394834518828c2),(1,p 0x1134529418c6)] ?_
  decide +kernel

theorem step40742 : Forces 14 118 11 [1,7,0,9,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78299⟩, True.intro⟩, step78300⟩, step78301⟩, step78302⟩, True.intro⟩, True.intro⟩, step78303⟩, step78304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21793 : Forces 14 118 10 [1,7,0,9,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step40742
  decide +kernel

theorem step21794 : Forces 14 118 10 [1,7,0,0,9,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0xdb66a9235482a992629134618830c2),(445,p 0xdb66a9235482a992628f34518828c2),(222,p 0x6d529492688c628b24318818c2),(444,p 0x6d529492668c628b24318818c2),(223,p 0x631818c6)] ?_
  decide +kernel

theorem step78305 : Forces 14 118 12 [1,7,0,0,0,9,0,6,4,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step126305 : Forces 14 118 13 [1,7,11,0,0,9,0,6,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step157457 : Forces 14 118 14 [1,7,11,12,0,9,0,6,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step172275 : Forces 14 118 15 [1,7,11,12,13,9,0,6,4,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step172276 : Forces 14 118 15 [1,7,11,12,13,9,14,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step172277 : Forces 14 118 15 [1,7,11,12,13,9,0,6,4,14,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step172278 : Forces 14 118 15 [1,7,11,12,13,9,0,6,4,0,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step157458 : Forces 14 118 14 [1,7,11,12,13,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step172275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172276⟩, True.intro⟩, True.intro⟩, step172277⟩, step172278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157459 : Forces 14 118 14 [1,7,11,12,0,9,13,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step157460 : Forces 14 118 14 [1,7,11,12,0,9,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 10 23 ?_
  decide +kernel

theorem step157461 : Forces 14 118 14 [1,7,11,12,0,9,0,6,4,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step126306 : Forces 14 118 13 [1,7,11,12,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157458⟩, True.intro⟩, step157459⟩, True.intro⟩, True.intro⟩, step157460⟩, step157461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126307 : Forces 14 118 13 [1,7,11,0,12,9,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa48d520a92730939478c41852082902),(666,p 0x36a94a4931ce6162106)] ?_
  decide +kernel

theorem step126308 : Forces 14 118 13 [1,7,11,0,0,9,12,6,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step126309 : Forces 14 118 13 [1,7,11,0,0,9,0,6,4,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e62678c41852082902)] ?_
  decide +kernel

theorem step126310 : Forces 14 118 13 [1,7,11,0,0,9,0,6,4,0,12,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41524e62668c41852082902),(3,p 0x529420e7162108),(2,p 0x162108)] ?_
  decide +kernel

theorem step78306 : Forces 14 118 12 [1,7,11,0,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126306⟩, step126307⟩, True.intro⟩, step126308⟩, True.intro⟩, True.intro⟩, step126309⟩, step126310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126311 : Forces 14 118 13 [1,7,0,11,0,9,0,6,4,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step157462 : Forces 14 118 14 [1,7,12,11,0,9,0,6,4,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step157463 : Forces 14 118 14 [1,7,12,11,13,9,0,6,4,0,0,3,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939441c8),(227,p 0x6d529492641cc)] ?_
  decide +kernel

theorem step157464 : Forces 14 118 14 [1,7,12,11,0,9,13,6,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step157465 : Forces 14 118 14 [1,7,12,11,0,9,0,6,4,13,0,3,2] [] Required := by
  refine collision 2 4 7 10 23 ?_
  decide +kernel

theorem step172279 : Forces 14 118 15 [1,7,12,11,0,9,0,6,4,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step172280 : Forces 14 118 15 [1,7,12,11,14,9,0,6,4,0,13,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step172281 : Forces 14 118 15 [1,7,12,11,0,9,14,6,4,0,13,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step172282 : Forces 14 118 15 [1,7,12,11,0,9,0,6,4,14,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step157466 : Forces 14 118 14 [1,7,12,11,0,9,0,6,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step172279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172280⟩, True.intro⟩, step172281⟩, True.intro⟩, True.intro⟩, step172282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126312 : Forces 14 118 13 [1,7,12,11,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step157462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157463⟩, True.intro⟩, step157464⟩, True.intro⟩, True.intro⟩, step157465⟩, step157466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126313 : Forces 14 118 13 [1,7,0,11,12,9,0,6,4,0,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x36d9aa48d520a94730939441c834618830c2),(715,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step126314 : Forces 14 118 13 [1,7,0,11,0,9,12,6,4,0,0,3,2] [] Required := by
  refine priced 10004 [(556,p 0x36d9aa48d520528e294626414834518828c2),(370,p 0xdaa529229481a294824418820c2),(555,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step126315 : Forces 14 118 13 [1,7,0,11,0,9,0,6,4,12,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x366ad435691ab41528e626414834518828c2),(166,p 0x366ad435691ab41524e61e31482c418820c2)] ?_
  decide +kernel

theorem step126316 : Forces 14 118 13 [1,7,0,11,0,9,0,6,4,0,12,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1b35491aa41524e626394834518828c2),(333,p 0x17294914a41320e61a294824418820c2),(1000,p 0xe738529418c6)] ?_
  decide +kernel

theorem step78307 : Forces 14 118 12 [1,7,0,11,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step126311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126312⟩, True.intro⟩, step126313⟩, True.intro⟩, step126314⟩, True.intro⟩, True.intro⟩, step126315⟩, step126316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78308 : Forces 14 118 12 [1,7,0,0,11,9,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34518828c2),(666,p 0x1b54a52498e730b24318818c2)] ?_
  decide +kernel

theorem step78309 : Forces 14 118 12 [1,7,0,0,0,9,11,6,4,0,0,3,2] [] Required := by
  refine priced 9998 [(86,p 0x6db35491aa40b51c528c4d33c618830c2),(345,p 0x6db35491aa40b51c528c4cf34518828c2),(86,p 0x6db35491aa40a51c528c4cf34518828c2),(86,p 0x1b54a524529034b24418818c2),(1035,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step78310 : Forces 14 118 12 [1,7,0,0,0,9,0,6,4,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a86ad235682e51cc4cf34518828c2)] ?_
  decide +kernel

theorem step78311 : Forces 14 118 12 [1,7,0,0,0,9,0,6,4,0,11,3,2] [] Required := by
  refine priced 10003 [(81,p 0x366a9235482e51cc4cd34518828c2),(569,p 0x366a9235482a49cc4cd34518828c2),(82,p 0x366a9235482a49cc44d2c418820c2),(325,p 0xa52841ce2c91c318818c2),(1951,p 0x739c59218c6)] ?_
  decide +kernel

theorem step40743 : Forces 14 118 11 [1,7,0,0,0,9,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step78305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78306⟩, step78307⟩, step78308⟩, True.intro⟩, step78309⟩, True.intro⟩, True.intro⟩, step78310⟩, step78311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21795 : Forces 14 118 10 [1,7,0,0,0,9,0,6,4,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step40743
  decide +kernel

theorem step21796 : Forces 14 118 10 [1,7,0,0,0,0,9,6,4,0,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step21797 : Forces 14 118 10 [1,7,0,0,0,0,0,6,4,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21798 : Forces 14 118 10 [1,7,0,0,0,0,0,6,4,0,9,3,2] [] Required := by
  refine priced 10003 [(370,p 0x6cd5246a905d344d2c518828c2),(371,p 0x6cd5246a905533cd2c518828c2),(3333,p 0x79a59218c6)] ?_
  decide +kernel

theorem step11737 : Forces 14 118 9 [1,7,0,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step21791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21792⟩, step21793⟩, step21794⟩, step21795⟩, step21796⟩, True.intro⟩, True.intro⟩, step21797⟩, step21798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4939 : Forces 14 118 8 [1,7,0,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11737
  decide +kernel

theorem step4940 : Forces 14 118 8 [1,0,7,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10000 [(244,p 0x1b6cd5246a905554cf18831a3082),(81,p 0x1b6cd5246a905534cf18831a3082),(244,p 0x1b6cd5246a905534cd1883162882),(285,p 0x1b54a52452904d134b1083122082),(40,p 0x1b54a52452904d134b10830e1882),(326,p 0x1b54a52452904cf34b10830e1882),(406,p 0x36529444d34910830e1882)] ?_
  decide +kernel

theorem step4941 : Forces 14 118 8 [1,0,0,7,0,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(500,p 0x1b6cd5246a905534c82906962882),(167,p 0x1b6cd5246a905534472906962882),(166,p 0x1b5ca52452904d33462904922082),(334,p 0xdaa52924cf3452904922082),(333,p 0x16b58631838a1082)] ?_
  decide +kernel

theorem step4942 : Forces 14 118 8 [1,0,0,0,7,0,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x1b6cd5246a9055324c52269a3082),(371,p 0x1b6cd5246a9055324c51e6962882),(370,p 0x36529444d18c51638e1882),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step4943 : Forces 14 118 8 [1,0,0,0,0,7,0,6,4,0,0,3,2] [] Required := by
  refine priced 10003 [(227,p 0x1b6cd5246a9054a3989a269a3082),(152,p 0x1b6cd5246a9054a39899e6962882),(303,p 0x1b6cd5246a9054939899e6962882),(379,p 0xdaa52924c839869648e1882),(681,p 0x2d6b1238a1082),(531,p 0x38a1082)] ?_
  decide +kernel

theorem step4944 : Forces 14 118 8 [1,0,0,0,0,0,7,6,4,0,0,3,2] [] Required := by
  refine priced 10002 [(58,p 0x1b6cd5246a9035472aaa689e3882),(410,p 0x1b6cd5246a9035472a9a26962882),(731,p 0x6d529492269648e1882),(263,p 0x6d529491e59248e1882),(994,p 0x59238a1082),(29,p 0x10840a1082)] ?_
  decide +kernel

theorem step4945 : Forces 14 118 8 [1,0,0,0,0,0,0,6,4,7,0,3,2] [] Required := by
  refine priced 10001 [(81,p 0x1b356a1ab48d5a0aaa89e6962882),(725,p 0x1b356a1ab48b5a0aa689e6962882),(81,p 0x1b356a1ab48b5a0aa679a5922082),(323,p 0xd5ac89e69238e1882),(242,p 0xf18c61238a1082)] ?_
  decide +kernel

theorem step4946 : Forces 14 118 8 [1,0,0,0,0,0,0,6,4,0,7,3,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step2101 : Forces 14 118 7 [1,0,0,0,0,0,0,6,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step4938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4939⟩, step4940⟩, step4941⟩, step4942⟩, step4943⟩, step4944⟩, True.intro⟩, True.intro⟩, step4945⟩, step4946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2102 : Forces 14 118 7 [1,0,0,0,0,0,0,0,4,6,0,3,2] [] Required := by
  refine priced 10004 [(145,p 0x366ad4356936aaa99e6962882),(578,p 0x366ad435692eaa689e6962882),(144,p 0x366ad435692eaa689a6962882),(116,p 0x366ad435692a9a27964922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2103 : Forces 14 118 7 [1,0,0,0,0,0,0,0,4,0,6,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1b3549329a699e6962882),(790,p 0x1b35492a9a679a5922082),(1579,p 0x2279a59238a1082)] ?_
  decide +kernel

theorem step2104 : Forces 14 118 7 [1,0,0,0,0,0,0,0,0,4,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x6cd5a8daeaa689e6962882),(2,p 0x6cd5a8aaa9a279a4922082),(2,p 0xd5ac9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11738 : Forces 14 118 9 [1,6,0,0,0,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step21799 : Forces 14 118 10 [1,6,8,0,0,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a278c41852082902),(2,p 0x1b356a2aaa689e68841842082102),(2,p 0x356b269a279a2108)] ?_
  decide +kernel

theorem step21800 : Forces 14 118 10 [1,6,8,9,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xd9ab51b55544f18a40a51852882942),(1,p 0xd9ab51555344f18a40a51852882942),(3,p 0x1b356a2aaa689e3148),(2,p 0xaa279a294a)] ?_
  decide +kernel

end Pure14L118
