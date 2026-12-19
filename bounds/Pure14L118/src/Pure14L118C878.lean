import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39521 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step75539 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step123216 : Forces 14 118 13 [1,7,10,11,0,9,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step123217 : Forces 14 118 13 [1,7,10,11,12,9,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123218 : Forces 14 118 13 [1,7,10,11,0,9,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step123219 : Forces 14 118 13 [1,7,10,11,0,9,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123220 : Forces 14 118 13 [1,7,10,11,0,9,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75540 : Forces 14 118 12 [1,7,10,11,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123217⟩, True.intro⟩, True.intro⟩, step123218⟩, True.intro⟩, step123219⟩, step123220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123221 : Forces 14 118 13 [1,7,10,0,11,9,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step123222 : Forces 14 118 13 [1,7,10,12,11,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd524a9483894184a0a),(476,p 0x1b6cd524a928389418420a),(477,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step123223 : Forces 14 118 13 [1,7,10,0,11,9,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step123224 : Forces 14 118 13 [1,7,10,0,11,9,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123225 : Forces 14 118 13 [1,7,10,0,11,9,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75541 : Forces 14 118 12 [1,7,10,0,11,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123223⟩, True.intro⟩, step123224⟩, step123225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75542 : Forces 14 118 12 [1,7,10,0,0,9,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step75543 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step75544 : Forces 14 118 12 [1,7,10,0,0,9,4,0,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step39522 : Forces 14 118 11 [1,7,10,0,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75540⟩, step75541⟩, True.intro⟩, True.intro⟩, step75542⟩, True.intro⟩, step75543⟩, step75544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75545 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step123226 : Forces 14 118 13 [1,7,11,10,0,9,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step123227 : Forces 14 118 13 [1,7,11,10,12,9,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step123228 : Forces 14 118 13 [1,7,11,10,0,9,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step123229 : Forces 14 118 13 [1,7,11,10,0,9,4,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step171370 : Forces 14 118 15 [1,7,11,10,0,9,4,0,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step171371 : Forces 14 118 15 [1,7,11,10,14,9,4,0,6,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x365a924c941c4a0c)] ?_
  decide +kernel

theorem step171372 : Forces 14 118 15 [1,7,11,10,0,9,4,14,6,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171373 : Forces 14 118 15 [1,7,11,10,0,9,4,0,6,14,12,3,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step155828 : Forces 14 118 14 [1,7,11,10,0,9,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step171370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171371⟩, True.intro⟩, True.intro⟩, step171372⟩, True.intro⟩, step171373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123230 : Forces 14 118 13 [1,7,11,10,0,9,4,0,6,0,12,3,2] [] Required := by
  refine advance 5 7 ?_ step155828
  decide +kernel

theorem step75546 : Forces 14 118 12 [1,7,11,10,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123227⟩, True.intro⟩, True.intro⟩, step123228⟩, True.intro⟩, step123229⟩, step123230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75547 : Forces 14 118 12 [1,7,0,10,11,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75548 : Forces 14 118 12 [1,7,0,10,0,9,4,11,6,0,0,3,2] [] Required := by
  refine priced 9999 [(95,p 0x36d9aa48d5206a8e294626494844718838c2),(667,p 0x1b6cd524529029472239482c418820c2),(190,p 0x6d529491e294824418820c2),(667,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step75549 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e25062239483c518828c2),(833,p 0x366ad435692a520e25062239482c418820c2)] ?_
  decide +kernel

theorem step123231 : Forces 14 118 13 [1,7,0,10,0,9,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step179605 : Forces 14 118 16 [1,7,12,10,0,9,4,0,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step186144 : Forces 14 118 18 [1,7,12,10,15,9,4,0,6,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step186145 : Forces 14 118 18 [1,7,12,10,15,9,4,17,6,0,11,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step186146 : Forces 14 118 18 [1,7,12,10,15,9,4,0,6,17,11,3,2] [] Required := by
  refine collision 4 7 9 11 28 ?_
  decide +kernel

theorem step184284 : Forces 14 118 17 [1,7,12,10,15,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step186144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186145⟩, True.intro⟩, step186146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179606 : Forces 14 118 16 [1,7,12,10,15,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184284
  decide +kernel

theorem step179607 : Forces 14 118 16 [1,7,12,10,0,9,4,15,6,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step179608 : Forces 14 118 16 [1,7,12,10,0,9,4,0,6,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step171374 : Forces 14 118 15 [1,7,12,10,0,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179606⟩, True.intro⟩, True.intro⟩, step179607⟩, True.intro⟩, step179608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155829 : Forces 14 118 14 [1,7,12,10,0,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171374
  decide +kernel

theorem step123232 : Forces 14 118 13 [1,7,12,10,0,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step155829
  decide +kernel

theorem step179609 : Forces 14 118 16 [1,7,0,10,12,9,4,0,6,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179610 : Forces 14 118 16 [1,7,15,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step179611 : Forces 14 118 16 [1,7,0,10,12,9,4,15,6,0,11,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step179612 : Forces 14 118 16 [1,7,0,10,12,9,4,0,6,15,11,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step171375 : Forces 14 118 15 [1,7,0,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step179609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179611⟩, True.intro⟩, step179612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155830 : Forces 14 118 14 [1,7,0,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171375
  decide +kernel

theorem step123233 : Forces 14 118 13 [1,7,0,10,12,9,4,0,6,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step155830
  decide +kernel

theorem step123234 : Forces 14 118 13 [1,7,0,10,0,9,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123235 : Forces 14 118 13 [1,7,0,10,0,9,4,0,6,12,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x890838529418c6),(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step75550 : Forces 14 118 12 [1,7,0,10,0,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123232⟩, True.intro⟩, step123233⟩, True.intro⟩, True.intro⟩, step123234⟩, True.intro⟩, step123235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39523 : Forces 14 118 11 [1,7,0,10,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75546⟩, True.intro⟩, step75547⟩, True.intro⟩, True.intro⟩, step75548⟩, True.intro⟩, step75549⟩, step75550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75551 : Forces 14 118 12 [1,7,0,0,10,9,4,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step75552 : Forces 14 118 12 [1,7,11,0,10,9,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step75553 : Forces 14 118 12 [1,7,0,11,10,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75554 : Forces 14 118 12 [1,7,0,0,10,9,4,11,6,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step75555 : Forces 14 118 12 [1,7,0,0,10,9,4,0,6,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad435692a520e250610828f3c518828c2),(833,p 0x366ad435692a520e250610828f2c418820c2)] ?_
  decide +kernel

theorem step123236 : Forces 14 118 13 [1,7,0,0,10,9,4,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step123237 : Forces 14 118 13 [1,7,12,0,10,9,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step123238 : Forces 14 118 13 [1,7,0,12,10,9,4,0,6,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step123239 : Forces 14 118 13 [1,7,0,0,10,9,4,12,6,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123240 : Forces 14 118 13 [1,7,0,0,10,9,4,0,6,12,11,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step75556 : Forces 14 118 12 [1,7,0,0,10,9,4,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step123236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123237⟩, step123238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123239⟩, True.intro⟩, step123240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39524 : Forces 14 118 11 [1,7,0,0,10,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step75551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75552⟩, step75553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75554⟩, True.intro⟩, step75555⟩, step75556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39525 : Forces 14 118 11 [1,7,0,0,0,9,4,10,6,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step39526 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step39527 : Forces 14 118 11 [1,7,0,0,0,9,4,0,6,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21247 : Forces 14 118 10 [1,7,0,0,0,9,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39522⟩, step39523⟩, step39524⟩, True.intro⟩, True.intro⟩, step39525⟩, True.intro⟩, step39526⟩, step39527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21248 : Forces 14 118 10 [1,7,0,0,0,0,4,9,6,0,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step21249 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4b94839344f34518828c2),(527,p 0xd9ab50d5a4a94839344f2c418820c2)] ?_
  decide +kernel

theorem step39528 : Forces 14 118 11 [1,7,0,0,0,0,4,0,6,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step75557 : Forces 14 118 12 [1,7,10,0,0,0,4,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step75558 : Forces 14 118 12 [1,7,10,11,0,0,4,0,6,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c941c79e2948)] ?_
  decide +kernel

theorem step155831 : Forces 14 118 14 [1,7,10,0,11,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step179613 : Forces 14 118 16 [1,7,10,13,11,0,4,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step179614 : Forces 14 118 16 [1,7,10,13,11,15,4,0,6,0,9,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step179615 : Forces 14 118 16 [1,7,10,13,11,0,4,15,6,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x54a524398c)] ?_
  decide +kernel

theorem step179616 : Forces 14 118 16 [1,7,10,13,11,0,4,0,6,15,9,3,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step171376 : Forces 14 118 15 [1,7,10,13,11,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179614⟩, True.intro⟩, step179615⟩, True.intro⟩, step179616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155832 : Forces 14 118 14 [1,7,10,13,11,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171376
  decide +kernel

theorem step155833 : Forces 14 118 14 [1,7,10,0,11,13,4,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step155834 : Forces 14 118 14 [1,7,10,0,11,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155835 : Forces 14 118 14 [1,7,10,0,11,0,4,0,6,13,9,3,2] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e44831468a41852082902),(1333,p 0x990838f1cc5162106),(1333,p 0x4210)] ?_
  decide +kernel

theorem step123241 : Forces 14 118 13 [1,7,10,0,11,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step155831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155832⟩, True.intro⟩, step155833⟩, True.intro⟩, step155834⟩, True.intro⟩, step155835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75559 : Forces 14 118 12 [1,7,10,0,11,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123241
  decide +kernel

theorem step75560 : Forces 14 118 12 [1,7,10,0,0,11,4,0,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step75561 : Forces 14 118 12 [1,7,10,0,0,0,4,11,6,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step75562 : Forces 14 118 12 [1,7,10,0,0,0,4,0,6,11,9,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step39529 : Forces 14 118 11 [1,7,10,0,0,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step75557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75558⟩, step75559⟩, step75560⟩, True.intro⟩, step75561⟩, True.intro⟩, step75562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75563 : Forces 14 118 12 [1,7,0,10,0,0,4,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step75564 : Forces 14 118 12 [1,7,11,10,0,0,4,0,6,0,9,3,2] [] Required := by
  refine priced 10001 [(769,p 0x6cc52499283913c62902946),(1539,p 0x2e52924c941c79a2948),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step155836 : Forces 14 118 14 [1,7,0,10,11,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155837 : Forces 14 118 14 [1,7,13,10,11,0,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179617 : Forces 14 118 16 [1,7,0,10,11,13,4,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step184285 : Forces 14 118 17 [1,7,15,10,11,13,4,0,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184286 : Forces 14 118 17 [1,7,15,10,11,13,4,16,6,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step184287 : Forces 14 118 17 [1,7,15,10,11,13,4,0,6,16,9,3,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step179618 : Forces 14 118 16 [1,7,15,10,11,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step184285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184286⟩, True.intro⟩, step184287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179619 : Forces 14 118 16 [1,7,0,10,11,13,4,15,6,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step179620 : Forces 14 118 16 [1,7,0,10,11,13,4,0,6,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step171377 : Forces 14 118 15 [1,7,0,10,11,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179619⟩, True.intro⟩, step179620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155838 : Forces 14 118 14 [1,7,0,10,11,13,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171377
  decide +kernel

theorem step179621 : Forces 14 118 16 [1,7,0,10,11,0,4,13,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179622 : Forces 14 118 16 [1,7,15,10,11,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step179623 : Forces 14 118 16 [1,7,0,10,11,15,4,13,6,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179624 : Forces 14 118 16 [1,7,0,10,11,0,4,13,6,15,9,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step171378 : Forces 14 118 15 [1,7,0,10,11,0,4,13,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179622⟩, True.intro⟩, True.intro⟩, step179623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155839 : Forces 14 118 14 [1,7,0,10,11,0,4,13,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171378
  decide +kernel

theorem step155840 : Forces 14 118 14 [1,7,0,10,11,0,4,0,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123242 : Forces 14 118 13 [1,7,0,10,11,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step155836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155837⟩, True.intro⟩, True.intro⟩, step155838⟩, True.intro⟩, step155839⟩, True.intro⟩, step155840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75565 : Forces 14 118 12 [1,7,0,10,11,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123242
  decide +kernel

theorem step75566 : Forces 14 118 12 [1,7,0,10,0,11,4,0,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step75567 : Forces 14 118 12 [1,7,0,10,0,0,4,11,6,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35491aa40d51c9a6414834518828c2),(2,p 0xa528796294824318818c2),(2,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step75568 : Forces 14 118 12 [1,7,0,10,0,0,4,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39530 : Forces 14 118 11 [1,7,0,10,0,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step75563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75564⟩, True.intro⟩, step75565⟩, step75566⟩, True.intro⟩, step75567⟩, True.intro⟩, step75568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75569 : Forces 14 118 12 [1,7,0,0,10,0,4,0,6,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step155841 : Forces 14 118 14 [1,7,11,0,10,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step179625 : Forces 14 118 16 [1,7,11,13,10,0,4,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step179626 : Forces 14 118 16 [1,7,11,13,10,15,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step179627 : Forces 14 118 16 [1,7,11,13,10,0,4,15,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step179628 : Forces 14 118 16 [1,7,11,13,10,0,4,0,6,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step171379 : Forces 14 118 15 [1,7,11,13,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179626⟩, True.intro⟩, step179627⟩, True.intro⟩, step179628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155842 : Forces 14 118 14 [1,7,11,13,10,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171379
  decide +kernel

theorem step179629 : Forces 14 118 16 [1,7,11,0,10,13,4,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step184288 : Forces 14 118 17 [1,7,11,15,10,13,4,0,6,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184289 : Forces 14 118 17 [1,7,11,15,10,13,4,16,6,0,9,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step184290 : Forces 14 118 17 [1,7,11,15,10,13,4,0,6,16,9,3,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step179630 : Forces 14 118 16 [1,7,11,15,10,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step184288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184289⟩, True.intro⟩, step184290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179631 : Forces 14 118 16 [1,7,11,0,10,13,4,15,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step179632 : Forces 14 118 16 [1,7,11,0,10,13,4,0,6,15,9,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step171380 : Forces 14 118 15 [1,7,11,0,10,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179631⟩, True.intro⟩, step179632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155843 : Forces 14 118 14 [1,7,11,0,10,13,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171380
  decide +kernel

theorem step155844 : Forces 14 118 14 [1,7,11,0,10,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step155845 : Forces 14 118 14 [1,7,11,0,10,0,4,0,6,13,9,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step123243 : Forces 14 118 13 [1,7,11,0,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step155841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155842⟩, True.intro⟩, step155843⟩, True.intro⟩, step155844⟩, True.intro⟩, step155845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75570 : Forces 14 118 12 [1,7,11,0,10,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123243
  decide +kernel

theorem step155846 : Forces 14 118 14 [1,7,0,11,10,0,4,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155847 : Forces 14 118 14 [1,7,13,11,10,0,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179633 : Forces 14 118 16 [1,7,0,11,10,13,4,0,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179634 : Forces 14 118 16 [1,7,15,11,10,13,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step179635 : Forces 14 118 16 [1,7,0,11,10,13,4,15,6,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step179636 : Forces 14 118 16 [1,7,0,11,10,13,4,0,6,15,9,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step171381 : Forces 14 118 15 [1,7,0,11,10,13,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179635⟩, True.intro⟩, step179636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155848 : Forces 14 118 14 [1,7,0,11,10,13,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171381
  decide +kernel

theorem step179637 : Forces 14 118 16 [1,7,0,11,10,0,4,13,6,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179638 : Forces 14 118 16 [1,7,15,11,10,0,4,13,6,0,9,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step179639 : Forces 14 118 16 [1,7,0,11,10,15,4,13,6,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179640 : Forces 14 118 16 [1,7,0,11,10,0,4,13,6,15,9,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step171382 : Forces 14 118 15 [1,7,0,11,10,0,4,13,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step179637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179638⟩, True.intro⟩, True.intro⟩, step179639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155849 : Forces 14 118 14 [1,7,0,11,10,0,4,13,6,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171382
  decide +kernel

theorem step155850 : Forces 14 118 14 [1,7,0,11,10,0,4,0,6,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123244 : Forces 14 118 13 [1,7,0,11,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step155846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155847⟩, True.intro⟩, True.intro⟩, step155848⟩, True.intro⟩, step155849⟩, True.intro⟩, step155850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75571 : Forces 14 118 12 [1,7,0,11,10,0,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123244
  decide +kernel

theorem step155851 : Forces 14 118 14 [1,7,0,0,10,11,4,0,6,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step155852 : Forces 14 118 14 [1,7,13,0,10,11,4,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step155853 : Forces 14 118 14 [1,7,0,13,10,11,4,0,6,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c418820c2),(2,p 0x842018c6)] ?_
  decide +kernel

theorem step155854 : Forces 14 118 14 [1,7,0,0,10,11,4,13,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step155855 : Forces 14 118 14 [1,7,0,0,10,11,4,0,6,13,9,3,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step123245 : Forces 14 118 13 [1,7,0,0,10,11,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step155851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155852⟩, step155853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155854⟩, True.intro⟩, step155855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75572 : Forces 14 118 12 [1,7,0,0,10,11,4,0,6,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step123245
  decide +kernel

theorem step75573 : Forces 14 118 12 [1,7,0,0,10,0,4,11,6,0,9,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51ca92629134518828c2),(1667,p 0x294a0e630b1c318818c2),(238,p 0x52941cc61218c6),(714,p 0x2108)] ?_
  decide +kernel

theorem step75574 : Forces 14 118 12 [1,7,0,0,10,0,4,0,6,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39531 : Forces 14 118 11 [1,7,0,0,10,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step75569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75570⟩, step75571⟩, True.intro⟩, step75572⟩, True.intro⟩, step75573⟩, True.intro⟩, step75574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39532 : Forces 14 118 11 [1,7,0,0,0,10,4,0,6,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step39533 : Forces 14 118 11 [1,7,0,0,0,0,4,10,6,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39534 : Forces 14 118 11 [1,7,0,0,0,0,4,0,6,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step21250 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step39528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39529⟩, step39530⟩, step39531⟩, step39532⟩, True.intro⟩, step39533⟩, True.intro⟩, step39534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
