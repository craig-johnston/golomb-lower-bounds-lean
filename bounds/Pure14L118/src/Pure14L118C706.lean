import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36551 : Forces 14 118 11 [1,7,0,0,0,9,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69307 : Forces 14 118 12 [1,7,10,0,0,9,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step115658 : Forces 14 118 13 [1,7,10,11,0,9,5,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115659 : Forces 14 118 13 [1,7,10,11,12,9,5,0,3,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step115660 : Forces 14 118 13 [1,7,10,11,0,9,5,12,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step115661 : Forces 14 118 13 [1,7,10,11,0,9,5,0,3,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step115662 : Forces 14 118 13 [1,7,10,11,0,9,5,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69308 : Forces 14 118 12 [1,7,10,11,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115659⟩, True.intro⟩, True.intro⟩, step115660⟩, True.intro⟩, step115661⟩, step115662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115663 : Forces 14 118 13 [1,7,10,0,11,9,5,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115664 : Forces 14 118 13 [1,7,10,12,11,9,5,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a9483894184a0a),(454,p 0x1b6cd524a948389418420a),(455,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step115665 : Forces 14 118 13 [1,7,10,0,11,9,5,12,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step115666 : Forces 14 118 13 [1,7,10,0,11,9,5,0,3,12,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830841478c41852082902),(555,p 0x1b356a1ab495290712830841468a41842082102)] ?_
  decide +kernel

theorem step115667 : Forces 14 118 13 [1,7,10,0,11,9,5,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69309 : Forces 14 118 12 [1,7,10,0,11,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115665⟩, True.intro⟩, step115666⟩, step115667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69310 : Forces 14 118 12 [1,7,10,0,0,9,5,11,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69311 : Forces 14 118 12 [1,7,10,0,0,9,5,0,3,11,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69312 : Forces 14 118 12 [1,7,10,0,0,9,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36552 : Forces 14 118 11 [1,7,10,0,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69308⟩, step69309⟩, True.intro⟩, True.intro⟩, step69310⟩, True.intro⟩, step69311⟩, step69312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69313 : Forces 14 118 12 [1,7,0,10,0,9,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115668 : Forces 14 118 13 [1,7,11,10,0,9,5,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step115669 : Forces 14 118 13 [1,7,11,10,12,9,5,0,3,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step115670 : Forces 14 118 13 [1,7,11,10,0,9,5,12,3,0,0,4,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step115671 : Forces 14 118 13 [1,7,11,10,0,9,5,0,3,12,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab495290714830f1ca40c51852882942),(278,p 0x6cd5a86ad254a41c4a0c3c62902946)] ?_
  decide +kernel

theorem step115672 : Forces 14 118 13 [1,7,11,10,0,9,5,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69314 : Forces 14 118 12 [1,7,11,10,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115669⟩, True.intro⟩, True.intro⟩, step115670⟩, True.intro⟩, step115671⟩, step115672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69315 : Forces 14 118 12 [1,7,0,10,11,9,5,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step69316 : Forces 14 118 12 [1,7,0,10,0,9,5,11,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69317 : Forces 14 118 12 [1,7,0,10,0,9,5,0,3,11,0,4,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step115673 : Forces 14 118 13 [1,7,0,10,0,9,5,0,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step151528 : Forces 14 118 14 [1,7,12,10,0,9,5,0,3,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step151529 : Forces 14 118 14 [1,7,12,10,13,9,5,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step151530 : Forces 14 118 14 [1,7,12,10,0,9,5,13,3,0,11,4,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step151531 : Forces 14 118 14 [1,7,12,10,0,9,5,0,3,13,11,4,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step115674 : Forces 14 118 13 [1,7,12,10,0,9,5,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step151528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151529⟩, True.intro⟩, True.intro⟩, step151530⟩, True.intro⟩, step151531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115675 : Forces 14 118 13 [1,7,0,10,12,9,5,0,3,0,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step115676 : Forces 14 118 13 [1,7,0,10,0,9,5,12,3,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step115677 : Forces 14 118 13 [1,7,0,10,0,9,5,0,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69318 : Forces 14 118 12 [1,7,0,10,0,9,5,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115674⟩, True.intro⟩, step115675⟩, True.intro⟩, True.intro⟩, step115676⟩, True.intro⟩, step115677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36553 : Forces 14 118 11 [1,7,0,10,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69314⟩, True.intro⟩, step69315⟩, True.intro⟩, True.intro⟩, step69316⟩, True.intro⟩, step69317⟩, step69318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36554 : Forces 14 118 11 [1,7,0,0,10,9,5,0,3,0,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x6db35492a520e250612828f34518828c2),(238,p 0x6db35492a520e250610828f2c418820c2),(238,p 0x1b54a52499083891c318818c2),(477,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step36555 : Forces 14 118 11 [1,7,0,0,0,9,5,10,3,0,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36556 : Forces 14 118 11 [1,7,0,0,0,9,5,0,3,10,0,4,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36557 : Forces 14 118 11 [1,7,0,0,0,9,5,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step19343 : Forces 14 118 10 [1,7,0,0,0,9,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36552⟩, step36553⟩, step36554⟩, True.intro⟩, True.intro⟩, step36555⟩, True.intro⟩, step36556⟩, step36557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19344 : Forces 14 118 10 [1,7,0,0,0,0,5,9,3,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step19345 : Forces 14 118 10 [1,7,0,0,0,0,5,0,3,9,0,4,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step36558 : Forces 14 118 11 [1,7,0,0,0,0,5,0,3,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step69319 : Forces 14 118 12 [1,7,10,0,0,0,5,0,3,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step69320 : Forces 14 118 12 [1,7,10,11,0,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step115678 : Forces 14 118 13 [1,7,10,0,11,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115679 : Forces 14 118 13 [1,7,10,12,11,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step115680 : Forces 14 118 13 [1,7,10,0,11,12,5,0,3,0,9,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step115681 : Forces 14 118 13 [1,7,10,0,11,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115682 : Forces 14 118 13 [1,7,10,0,11,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69321 : Forces 14 118 12 [1,7,10,0,11,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115679⟩, True.intro⟩, step115680⟩, True.intro⟩, step115681⟩, True.intro⟩, step115682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115683 : Forces 14 118 13 [1,7,10,0,0,11,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step115684 : Forces 14 118 13 [1,7,10,12,0,11,5,0,3,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0x366a924c941c4a0c3c62902946),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step168992 : Forces 14 118 15 [1,7,10,0,12,11,5,0,3,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step168993 : Forces 14 118 15 [1,7,10,14,12,11,5,0,3,0,9,4,2] [] Required := by
  refine priced 8 [(1,p 0x366a924c941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step168994 : Forces 14 118 15 [1,7,10,0,12,11,5,14,3,0,9,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step168995 : Forces 14 118 15 [1,7,10,0,12,11,5,0,3,14,9,4,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151532 : Forces 14 118 14 [1,7,10,0,12,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step168992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168994⟩, True.intro⟩, step168995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115685 : Forces 14 118 13 [1,7,10,0,12,11,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step151532
  decide +kernel

theorem step115686 : Forces 14 118 13 [1,7,10,0,0,11,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115687 : Forces 14 118 13 [1,7,10,0,0,11,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69322 : Forces 14 118 12 [1,7,10,0,0,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115684⟩, step115685⟩, True.intro⟩, True.intro⟩, step115686⟩, True.intro⟩, step115687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69323 : Forces 14 118 12 [1,7,10,0,0,0,5,11,3,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0x1529491e5922106)] ?_
  decide +kernel

theorem step69324 : Forces 14 118 12 [1,7,10,0,0,0,5,0,3,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step36559 : Forces 14 118 11 [1,7,10,0,0,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step69319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69320⟩, step69321⟩, step69322⟩, True.intro⟩, step69323⟩, True.intro⟩, step69324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69325 : Forces 14 118 12 [1,7,0,10,0,0,5,0,3,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step69326 : Forces 14 118 12 [1,7,11,10,0,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step115688 : Forces 14 118 13 [1,7,0,10,11,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115689 : Forces 14 118 13 [1,7,12,10,11,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step168996 : Forces 14 118 15 [1,7,0,10,11,12,5,0,3,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168997 : Forces 14 118 15 [1,7,14,10,11,12,5,0,3,0,9,4,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step168998 : Forces 14 118 15 [1,7,0,10,11,12,5,14,3,0,9,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168999 : Forces 14 118 15 [1,7,0,10,11,12,5,0,3,14,9,4,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151533 : Forces 14 118 14 [1,7,0,10,11,12,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step168996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168998⟩, True.intro⟩, step168999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115690 : Forces 14 118 13 [1,7,0,10,11,12,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step151533
  decide +kernel

theorem step115691 : Forces 14 118 13 [1,7,0,10,11,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115692 : Forces 14 118 13 [1,7,0,10,11,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69327 : Forces 14 118 12 [1,7,0,10,11,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115689⟩, True.intro⟩, True.intro⟩, step115690⟩, True.intro⟩, step115691⟩, True.intro⟩, step115692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115693 : Forces 14 118 13 [1,7,0,10,0,11,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115694 : Forces 14 118 13 [1,7,12,10,0,11,5,0,3,0,9,4,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step169000 : Forces 14 118 15 [1,7,0,10,12,11,5,0,3,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step169001 : Forces 14 118 15 [1,7,14,10,12,11,5,0,3,0,9,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step169002 : Forces 14 118 15 [1,7,0,10,12,11,5,14,3,0,9,4,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step169003 : Forces 14 118 15 [1,7,0,10,12,11,5,0,3,14,9,4,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step151534 : Forces 14 118 14 [1,7,0,10,12,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step169000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169002⟩, True.intro⟩, step169003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115695 : Forces 14 118 13 [1,7,0,10,12,11,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step151534
  decide +kernel

theorem step115696 : Forces 14 118 13 [1,7,0,10,0,11,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115697 : Forces 14 118 13 [1,7,0,10,0,11,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69328 : Forces 14 118 12 [1,7,0,10,0,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115694⟩, True.intro⟩, step115695⟩, True.intro⟩, True.intro⟩, step115696⟩, True.intro⟩, step115697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69329 : Forces 14 118 12 [1,7,0,10,0,0,5,11,3,0,9,4,2] [] Required := by
  refine priced 9999 [(625,p 0x1b35491aa40a51c9a6414834518828c2),(937,p 0x54a524796294824318818c2),(625,p 0x318c)] ?_
  decide +kernel

theorem step69330 : Forces 14 118 12 [1,7,0,10,0,0,5,0,3,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36560 : Forces 14 118 11 [1,7,0,10,0,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step69325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69326⟩, True.intro⟩, step69327⟩, step69328⟩, True.intro⟩, step69329⟩, True.intro⟩, step69330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69331 : Forces 14 118 12 [1,7,0,0,10,0,5,0,3,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step115698 : Forces 14 118 13 [1,7,11,0,10,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115699 : Forces 14 118 13 [1,7,11,12,10,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step169004 : Forces 14 118 15 [1,7,11,0,10,12,5,0,3,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step183559 : Forces 14 118 17 [1,7,11,14,10,12,5,0,3,0,9,4,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step183560 : Forces 14 118 17 [1,7,11,14,10,12,5,16,3,0,9,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step183561 : Forces 14 118 17 [1,7,11,14,10,12,5,0,3,16,9,4,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step177944 : Forces 14 118 16 [1,7,11,14,10,12,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step183559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183560⟩, True.intro⟩, step183561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169005 : Forces 14 118 15 [1,7,11,14,10,12,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 13 ?_ step177944
  decide +kernel

theorem step169006 : Forces 14 118 15 [1,7,11,0,10,12,5,14,3,0,9,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step169007 : Forces 14 118 15 [1,7,11,0,10,12,5,0,3,14,9,4,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step151535 : Forces 14 118 14 [1,7,11,0,10,12,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step169004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169006⟩, True.intro⟩, step169007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115700 : Forces 14 118 13 [1,7,11,0,10,12,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step151535
  decide +kernel

theorem step115701 : Forces 14 118 13 [1,7,11,0,10,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115702 : Forces 14 118 13 [1,7,11,0,10,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69332 : Forces 14 118 12 [1,7,11,0,10,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115699⟩, True.intro⟩, step115700⟩, True.intro⟩, step115701⟩, True.intro⟩, step115702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115703 : Forces 14 118 13 [1,7,0,11,10,0,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115704 : Forces 14 118 13 [1,7,12,11,10,0,5,0,3,0,9,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c73143988),(1,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step115705 : Forces 14 118 13 [1,7,0,11,10,12,5,0,3,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step115706 : Forces 14 118 13 [1,7,0,11,10,0,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115707 : Forces 14 118 13 [1,7,0,11,10,0,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69333 : Forces 14 118 12 [1,7,0,11,10,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115704⟩, True.intro⟩, True.intro⟩, step115705⟩, True.intro⟩, step115706⟩, True.intro⟩, step115707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115708 : Forces 14 118 13 [1,7,0,0,10,11,5,0,3,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step169008 : Forces 14 118 15 [1,7,12,0,10,11,5,0,3,0,9,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step169009 : Forces 14 118 15 [1,7,12,14,10,11,5,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step169010 : Forces 14 118 15 [1,7,12,0,10,11,5,14,3,0,9,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step169011 : Forces 14 118 15 [1,7,12,0,10,11,5,0,3,14,9,4,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step151536 : Forces 14 118 14 [1,7,12,0,10,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step169008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169010⟩, True.intro⟩, step169011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115709 : Forces 14 118 13 [1,7,12,0,10,11,5,0,3,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step151536
  decide +kernel

theorem step115710 : Forces 14 118 13 [1,7,0,12,10,11,5,0,3,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step115711 : Forces 14 118 13 [1,7,0,0,10,11,5,12,3,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step115712 : Forces 14 118 13 [1,7,0,0,10,11,5,0,3,12,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step69334 : Forces 14 118 12 [1,7,0,0,10,11,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step115708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115709⟩, step115710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115711⟩, True.intro⟩, step115712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69335 : Forces 14 118 12 [1,7,0,0,10,0,5,11,3,0,9,4,2] [] Required := by
  refine priced 13 [(1,p 0x1b354916a40a51c992628f2c518828c2),(1,p 0x54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step69336 : Forces 14 118 12 [1,7,0,0,10,0,5,0,3,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step36561 : Forces 14 118 11 [1,7,0,0,10,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step69331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69332⟩, step69333⟩, True.intro⟩, step69334⟩, True.intro⟩, step69335⟩, True.intro⟩, step69336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36562 : Forces 14 118 11 [1,7,0,0,0,10,5,0,3,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step36563 : Forces 14 118 11 [1,7,0,0,0,0,5,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step36564 : Forces 14 118 11 [1,7,0,0,0,0,5,0,3,10,9,4,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step19346 : Forces 14 118 10 [1,7,0,0,0,0,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step36558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36559⟩, step36560⟩, step36561⟩, step36562⟩, True.intro⟩, step36563⟩, True.intro⟩, step36564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10172 : Forces 14 118 9 [1,0,7,0,0,0,5,0,3,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36565 : Forces 14 118 11 [1,8,7,0,0,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step36566 : Forces 14 118 11 [1,8,7,10,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step69337 : Forces 14 118 12 [1,8,7,0,10,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step69338 : Forces 14 118 12 [1,8,7,11,10,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(247,p 0xdb66a9254a41c99062873103186),(123,p 0xdb66a9254a41c98e62873103186),(371,p 0x6db35492a520e4c73143188),(123,p 0x6db35492a4a0e4c73143188),(741,p 0x36a94a49325071e398a)] ?_
  decide +kernel

theorem step69339 : Forces 14 118 12 [1,8,7,0,10,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step69340 : Forces 14 118 12 [1,8,7,0,10,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step69341 : Forces 14 118 12 [1,8,7,0,10,0,5,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69342 : Forces 14 118 12 [1,8,7,0,10,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step36567 : Forces 14 118 11 [1,8,7,0,10,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69338⟩, True.intro⟩, step69339⟩, True.intro⟩, step69340⟩, True.intro⟩, step69341⟩, step69342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36568 : Forces 14 118 11 [1,8,7,0,0,10,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step36569 : Forces 14 118 11 [1,8,7,0,0,0,5,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step36570 : Forces 14 118 11 [1,8,7,0,0,0,5,0,3,10,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a278c41852082902),(172,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step36571 : Forces 14 118 11 [1,8,7,0,0,0,5,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step19347 : Forces 14 118 10 [1,8,7,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36566⟩, step36567⟩, step36568⟩, True.intro⟩, step36569⟩, True.intro⟩, step36570⟩, step36571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10173 : Forces 14 118 9 [1,8,7,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19347
  decide +kernel

theorem step10174 : Forces 14 118 9 [1,0,7,8,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(126,p 0xdb66a925ca41c9a239481ca3162882),(462,p 0xdb66a925ca41c9a2394818a3162882),(126,p 0xdb66a9254a41c9a2394818a3162882),(84,p 0xdb66a924c941c99e314814a3122082),(294,p 0x6d72949264a0e44f14a4122082),(42,p 0x1b5ca524990838f14a5122082),(295,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step10175 : Forces 14 118 9 [1,0,7,0,8,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0xdb66a925ca41c992628f1883162882),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10176 : Forces 14 118 9 [1,0,7,0,0,8,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(476,p 0xdb66a9254a41c4a0c4cf1c83162882),(476,p 0xdb66a9254941c4a0c3cd1483122082),(477,p 0x6d52949264a0e34910830e1882)] ?_
  decide +kernel

theorem step10177 : Forces 14 118 9 [1,0,7,0,0,0,5,8,3,0,0,4,2] [] Required := by
  refine priced 10001 [(173,p 0xdb66a92354818a3954d11c83162882),(195,p 0xdb66a92354816a3954cf1883162882),(498,p 0xdae5292294814a3933cb1483122082),(216,p 0x36a94a48f34b10830e1882),(585,p 0x36a94a48f2cb10830e1882),(216,p 0x3652943cb10840e1882)] ?_
  decide +kernel

theorem step10178 : Forces 14 118 9 [1,0,7,0,0,0,5,0,3,8,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xd9ab50d5a4b94839344f1883162882),(121,p 0xd9ab50d5a4b9483933cb1083122082),(120,p 0x356b26420e3cd10840e1882)] ?_
  decide +kernel

theorem step10179 : Forces 14 118 9 [1,0,7,0,0,0,5,0,3,0,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd52499283933cd1483122082),(1,p 0x54a524992838f34b10830e1882)] ?_
  decide +kernel

theorem step4340 : Forces 14 118 8 [1,0,7,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step10172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10173⟩, True.intro⟩, step10174⟩, step10175⟩, step10176⟩, True.intro⟩, step10177⟩, True.intro⟩, step10178⟩, step10179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4341 : Forces 14 118 8 [1,0,0,7,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(152,p 0x1b6cd524a9483934c72906962882),(151,p 0x1b6cd524a9483934472906962882),(152,p 0x1b6cd524a9483934472905962882),(151,p 0x1b6cd524a9483933c72905922082),(303,p 0x1b6cd524a9283933c72905922082),(606,p 0x1b54a524992838f34529048e1882)] ?_
  decide +kernel

theorem step4342 : Forces 14 118 8 [1,0,0,0,7,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 9997 [(476,p 0x1b6cd524b94839324c51e6962882),(476,p 0x1b6cd524a94839324c51e5962882),(953,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step10180 : Forces 14 118 9 [1,0,0,0,0,7,5,0,3,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36572 : Forces 14 118 11 [1,8,0,0,0,7,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69343 : Forces 14 118 12 [1,8,10,0,0,7,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step69344 : Forces 14 118 12 [1,8,10,11,0,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10003 [(455,p 0x36d9aa49529071283111ca40c51852882942),(454,p 0xdb66a9254941c4a0c3c72902946),(455,p 0x6d72949264a0e25061e2948)] ?_
  decide +kernel

theorem step69345 : Forces 14 118 12 [1,8,10,0,11,7,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step69346 : Forces 14 118 12 [1,8,10,0,0,7,5,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step69347 : Forces 14 118 12 [1,8,10,0,0,7,5,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x366ad435692e520e29062678c41862083102),(263,p 0x366ad435692e520e29062678c41852082902),(527,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step69348 : Forces 14 118 12 [1,8,10,0,0,7,5,0,3,0,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e25061e78a41842082102),(1,p 0x2a52924c941c7962106)] ?_
  decide +kernel

theorem step36573 : Forces 14 118 11 [1,8,10,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69344⟩, step69345⟩, True.intro⟩, True.intro⟩, step69346⟩, True.intro⟩, step69347⟩, step69348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36574 : Forces 14 118 11 [1,8,0,10,0,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(377,p 0x6db35492a520e250626394834518828c2),(566,p 0x6db35492a4a0e25061e39482c418820c2),(378,p 0x6d72949264a0e25061e294824418820c2)] ?_
  decide +kernel

theorem step36575 : Forces 14 118 11 [1,8,0,0,10,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 9997 [(714,p 0x6db35492a520e250612828f34518828c2),(238,p 0x6db35492a520e250610828f2c418820c2),(238,p 0x1b54a52499083891c318818c2),(477,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step36576 : Forces 14 118 11 [1,8,0,0,0,7,5,10,3,0,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36577 : Forces 14 118 11 [1,8,0,0,0,7,5,0,3,10,0,4,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36578 : Forces 14 118 11 [1,8,0,0,0,7,5,0,3,0,10,4,2] [] Required := by
  refine priced 20 [(2,p 0x366a9254941c4a0c3cf2c418820c2),(1,p 0x2a52924c941c420c3cb24318818c2),(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step19348 : Forces 14 118 10 [1,8,0,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36573⟩, step36574⟩, step36575⟩, True.intro⟩, True.intro⟩, step36576⟩, True.intro⟩, step36577⟩, step36578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10181 : Forces 14 118 9 [1,8,0,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19348
  decide +kernel

theorem step10182 : Forces 14 118 9 [1,0,8,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(476,p 0xdb66a9254a41c4a0c4cf1c83162882),(476,p 0xdb66a9254941c4a0c3cd1483122082),(477,p 0x6d52949264a0e34910830e1882)] ?_
  decide +kernel

theorem step10183 : Forces 14 118 9 [1,0,0,8,0,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(156,p 0xdb66a926cb41c520c4c929079a3082),(625,p 0xdb66a9254941c4a0c3c72906922082),(157,p 0xdb6629254941c4a0c3c72905922082),(156,p 0xdae52924c941c4a0c3c62904922082),(156,p 0xdaa52924c941c4a0c3452904922082)] ?_
  decide +kernel

theorem step10184 : Forces 14 118 9 [1,0,0,0,8,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9264a41c4a0c25051e69a3082),(382,p 0xdb66a925ca41c4a0c25051e6962882),(76,p 0x6db35492a4a0e25061e6962882),(229,p 0x6db35492a4a0e25061a5922082),(153,p 0x6db31492a4a0e25061a5922082),(382,p 0x36a94a49325071648e1882),(76,p 0xdaa529225081248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step10185 : Forces 14 118 9 [1,0,0,0,0,7,5,8,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c89e6962882),(2,p 0x36d94a48a52079a4922082),(2,p 0x6ca52869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10186 : Forces 14 118 9 [1,0,0,0,0,7,5,0,3,8,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xd9ab50d5a4b94838941889e6962882),(121,p 0xd9ab50d5a4b9483894187964922082),(120,p 0x6ad64c841c69238e1882)] ?_
  decide +kernel

theorem step10187 : Forces 14 118 9 [1,0,0,0,0,7,5,0,3,0,8,4,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step4343 : Forces 14 118 8 [1,0,0,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step10180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10181⟩, step10182⟩, step10183⟩, step10184⟩, True.intro⟩, True.intro⟩, step10185⟩, True.intro⟩, step10186⟩, step10187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4344 : Forces 14 118 8 [1,0,0,0,0,0,5,7,3,0,0,4,2] [] Required := by
  refine priced 10000 [(271,p 0x1b6cd5246a9035472a9a67962882),(407,p 0x1b6cd5245a902947269a25962882),(34,p 0x1b5ca52452902947265964922082),(169,p 0x6d529492259648e1882),(238,p 0x1b294a1e59648e1882),(169,p 0x1b294a1e59248e1882)] ?_
  decide +kernel

theorem step4345 : Forces 14 118 8 [1,0,0,0,0,0,5,0,3,7,0,4,2] [] Required := by
  refine priced 10000 [(108,p 0x1b356a1ab49729072a99e6962882),(22,p 0x1b356a1ab49729072a89e6962882),(669,p 0x1b356a1ab49729072689e6962882),(108,p 0x1b356a1ab49729072689a5922082),(22,p 0x1b356a1ab4952907267964922082),(65,p 0x1b356a1ab4952507227924922082),(21,p 0x1b356a16b4952507227924922082)] ?_
  decide +kernel

theorem step4346 : Forces 14 118 8 [1,0,0,0,0,0,5,0,3,0,7,4,2] [] Required := by
  refine priced 9998 [(89,p 0xd9aa49729072699e6962882),(268,p 0xd9aa49729072699e5962882),(89,p 0xd9aa49729072689e5962882),(536,p 0xd9aa49325072679a5922082),(268,p 0xb94a49325071e69648e1882),(893,p 0x21081a59238a1082),(89,p 0x34529438a1082),(89,p 0x529438a1082)] ?_
  decide +kernel

theorem step1078 : Forces 14 118 6 [1,0,0,0,0,0,0,5,3,0,0,4,2] [] Required := by
  refine priced 9999 [(156,p 0x36d9aa48d520aaa9a269a3082),(365,p 0x36d9aa48d520aa69a26962882),(156,p 0x36d9aa48d520aa699a6962882),(208,p 0x36a94a48a5209a26964922082),(157,p 0x6ca52889e69248e1882),(104,p 0x6ca52889a59248e1882),(156,p 0x6ca52889a59238e1882),(156,p 0x18c61238a1082),(521,p 0xa1082)] ?_
  decide +kernel

theorem step1079 : Forces 14 118 6 [1,0,0,0,0,0,0,0,3,5,0,4,2] [] Required := by
  refine priced 10000 [(120,p 0x366ad435692eaaa89e6962882),(723,p 0x366ad435692eaa689e6962882),(121,p 0x366ad435692eaa67964922082),(120,p 0x356b2689e69238e1882),(61,p 0x3c731838a1082),(843,p 0xa1082)] ?_
  decide +kernel

theorem step1080 : Forces 14 118 6 [1,0,0,0,0,0,0,0,3,0,5,4,2] [] Required := by
  refine priced 10001 [(111,p 0x1b354932aa689e6962882),(167,p 0x1b35492eaa689e6962882),(111,p 0x1b35492e9a679a5922082),(500,p 0x1b3549269a679a5922082),(111,p 0x1b3549269a669a4922082),(278,p 0x1729492699e69648e1882),(278,p 0x2679a69238a1082),(888,p 0x2279a59238a1082)] ?_
  decide +kernel

theorem step402 : Forces 14 118 5 [1,0,0,0,0,0,0,0,0,3,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8daeaa689e6962882),(2,p 0x1b6cd5a8aaa9a279a4922082),(2,p 0x6cd5ac9a689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1975 : Forces 14 118 7 [1,4,0,0,0,0,0,0,0,3,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb66ad46d755344f34518828c2),(2,p 0xdb66ad45554d13cd24418820c2),(2,p 0x366ad64d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1976 : Forces 14 118 7 [1,4,6,0,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x6db356a36baaaa278c41862083102),(167,p 0x6db356a2eaaa89e68a41852082902),(167,p 0x6db356a2eaa689e68a41842082102),(166,p 0x6db356a2eaa689e58a41842082102),(334,p 0x6db356a2aaa689e58841842082102),(333,p 0x1b2d6b2689e6962108),(833,p 0x6cb5ac9a279a294a)] ?_
  decide +kernel

theorem step1977 : Forces 14 118 7 [1,4,0,6,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6db356a36baa9a2394834518828c2),(1,p 0x6db356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step4347 : Forces 14 118 8 [1,4,0,0,6,0,0,0,0,3,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa990628f34518828c2),(2,p 0x6db356a2aaa688e628d24418820c2),(2,p 0x1b356b269a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4348 : Forces 14 118 8 [1,4,7,0,6,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(357,p 0x36d9ab51b55544831468c41852082902),(714,p 0x36d9ab51755544831468a41852082902),(715,p 0x1b5cb5a8aa279a318a),(357,p 0x1b2d6b2689e318c),(357,p 0xd63089e318c)] ?_
  decide +kernel

end Pure14L118
