import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36244 : Forces 14 118 11 [1,4,0,7,0,0,9,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36245 : Forces 14 118 11 [1,4,10,7,0,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492a520e4cf1ca40c51862883142),(454,p 0x6db35492a4a0e44f18a40a51852882942),(1515,p 0xdaa52924c941c79a2948),(1061,p 0x318c)] ?_
  decide +kernel

theorem step68693 : Forces 14 118 12 [1,4,0,7,10,0,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68694 : Forces 14 118 12 [1,4,11,7,10,0,9,0,3,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step68695 : Forces 14 118 12 [1,4,0,7,10,11,9,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step68696 : Forces 14 118 12 [1,4,0,7,10,0,9,11,3,0,0,6,2] [] Required := by
  refine priced 10004 [(652,p 0x36d9aa48b520528e4c9314398834518828c2),(218,p 0x36d9aa48b520528e4c8314398834518828c2),(217,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step68697 : Forces 14 118 12 [1,4,0,7,10,0,9,0,3,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step68698 : Forces 14 118 12 [1,4,0,7,10,0,9,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step36246 : Forces 14 118 11 [1,4,0,7,10,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68694⟩, True.intro⟩, True.intro⟩, step68695⟩, True.intro⟩, step68696⟩, True.intro⟩, step68697⟩, step68698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68699 : Forces 14 118 12 [1,4,0,7,0,10,9,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68700 : Forces 14 118 12 [1,4,11,7,0,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step68701 : Forces 14 118 12 [1,4,0,7,11,10,9,0,3,0,0,6,2] [] Required := by
  refine priced 10001 [(71,p 0x36d9aa49729071283094144a083c618830c2),(213,p 0x36d9aa49729071283094144a0834618830c2),(71,p 0x1b6cd524b9483894184a0a34618830c2),(496,p 0x1b6cd524b948389418420a34518828c2),(71,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step115073 : Forces 14 118 13 [1,4,0,7,0,10,9,11,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115074 : Forces 14 118 13 [1,4,12,7,0,10,9,11,3,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step115075 : Forces 14 118 13 [1,4,0,7,12,10,9,11,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step115076 : Forces 14 118 13 [1,4,0,7,0,10,9,11,3,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step115077 : Forces 14 118 13 [1,4,0,7,0,10,9,11,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step68702 : Forces 14 118 12 [1,4,0,7,0,10,9,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115074⟩, True.intro⟩, step115075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115076⟩, step115077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68703 : Forces 14 118 12 [1,4,0,7,0,10,9,0,3,11,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad435692e520e290622394834518828c2),(334,p 0x366ad435692e520e250622394834518828c2),(333,p 0x366ad435692e520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step68704 : Forces 14 118 12 [1,4,0,7,0,10,9,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step36247 : Forces 14 118 11 [1,4,0,7,0,10,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68700⟩, True.intro⟩, step68701⟩, True.intro⟩, True.intro⟩, step68702⟩, True.intro⟩, step68703⟩, step68704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68705 : Forces 14 118 12 [1,4,0,7,0,0,9,10,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step68706 : Forces 14 118 12 [1,4,11,7,0,0,9,10,3,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step68707 : Forces 14 118 12 [1,4,0,7,11,0,9,10,3,0,0,6,2] [] Required := by
  refine priced 10004 [(652,p 0x36d9aa48b520528e4c9314398834518828c2),(218,p 0x36d9aa48b520528e4c8314398834518828c2),(217,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step115078 : Forces 14 118 13 [1,4,0,7,0,11,9,10,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115079 : Forces 14 118 13 [1,4,12,7,0,11,9,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step115080 : Forces 14 118 13 [1,4,0,7,12,11,9,10,3,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step115081 : Forces 14 118 13 [1,4,0,7,0,11,9,10,3,12,0,6,2] [] Required := by
  refine priced 10003 [(80,p 0x6cd5a86ad2356826394834618830c2),(16,p 0x6cd5a86ad22d6826394834618830c2),(605,p 0x6cd5a86ad22d6822394834518828c2),(127,p 0x366ad431691e31482c418820c2),(159,p 0x3662d42d691e294824418820c2),(32,p 0x356b1a294824418820c2),(255,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step115082 : Forces 14 118 13 [1,4,0,7,0,11,9,10,3,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step68708 : Forces 14 118 12 [1,4,0,7,0,11,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115079⟩, True.intro⟩, step115080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115081⟩, step115082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68709 : Forces 14 118 12 [1,4,0,7,0,0,9,10,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step68710 : Forces 14 118 12 [1,4,0,7,0,0,9,10,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36248 : Forces 14 118 11 [1,4,0,7,0,0,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68706⟩, True.intro⟩, step68707⟩, step68708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68709⟩, step68710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36249 : Forces 14 118 11 [1,4,0,7,0,0,9,0,3,10,0,6,2] [] Required := by
  refine priced 1667 [(145,p 0x6cd5a86ad25ca41c9a2394834518828c2),(24,p 0x6cd5a86ad254a41c99a294824418820c2)] ?_
  decide +kernel

theorem step68711 : Forces 14 118 12 [1,4,0,7,0,0,9,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68712 : Forces 14 118 12 [1,4,11,7,0,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step68713 : Forces 14 118 12 [1,4,0,7,11,0,9,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step115083 : Forces 14 118 13 [1,4,0,7,0,11,9,0,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115084 : Forces 14 118 13 [1,4,12,7,0,11,9,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step151250 : Forces 14 118 14 [1,4,0,7,12,11,9,0,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151251 : Forces 14 118 14 [1,4,13,7,12,11,9,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151252 : Forces 14 118 14 [1,4,0,7,12,11,9,13,3,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step151253 : Forces 14 118 14 [1,4,0,7,12,11,9,0,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115085 : Forces 14 118 13 [1,4,0,7,12,11,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151252⟩, True.intro⟩, step151253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151254 : Forces 14 118 14 [1,4,0,7,0,11,9,12,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151255 : Forces 14 118 14 [1,4,13,7,0,11,9,12,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151256 : Forces 14 118 14 [1,4,0,7,13,11,9,12,3,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step151257 : Forces 14 118 14 [1,4,0,7,0,11,9,12,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115086 : Forces 14 118 13 [1,4,0,7,0,11,9,12,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151255⟩, True.intro⟩, step151256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115087 : Forces 14 118 13 [1,4,0,7,0,11,9,0,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68714 : Forces 14 118 12 [1,4,0,7,0,11,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115084⟩, True.intro⟩, step115085⟩, True.intro⟩, True.intro⟩, step115086⟩, True.intro⟩, step115087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115088 : Forces 14 118 13 [1,4,0,7,0,0,9,11,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115089 : Forces 14 118 13 [1,4,12,7,0,0,9,11,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step151258 : Forces 14 118 14 [1,4,0,7,12,0,9,11,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step151259 : Forces 14 118 14 [1,4,13,7,12,0,9,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177898 : Forces 14 118 16 [1,4,0,7,12,13,9,11,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177899 : Forces 14 118 16 [1,4,15,7,12,13,9,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step177900 : Forces 14 118 16 [1,4,0,7,12,13,9,11,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168771 : Forces 14 118 15 [1,4,0,7,12,13,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151260 : Forces 14 118 14 [1,4,0,7,12,13,9,11,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step168771
  decide +kernel

theorem step151261 : Forces 14 118 14 [1,4,0,7,12,0,9,11,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115090 : Forces 14 118 13 [1,4,0,7,12,0,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151259⟩, True.intro⟩, True.intro⟩, step151260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151262 : Forces 14 118 14 [1,4,0,7,0,12,9,11,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151263 : Forces 14 118 14 [1,4,13,7,0,12,9,11,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151264 : Forces 14 118 14 [1,4,0,7,13,12,9,11,3,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step151265 : Forces 14 118 14 [1,4,0,7,0,12,9,11,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115091 : Forces 14 118 13 [1,4,0,7,0,12,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151263⟩, True.intro⟩, step151264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115092 : Forces 14 118 13 [1,4,0,7,0,0,9,11,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step68715 : Forces 14 118 12 [1,4,0,7,0,0,9,11,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115089⟩, True.intro⟩, step115090⟩, step115091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68716 : Forces 14 118 12 [1,4,0,7,0,0,9,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36250 : Forces 14 118 11 [1,4,0,7,0,0,9,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68712⟩, True.intro⟩, step68713⟩, step68714⟩, True.intro⟩, step68715⟩, True.intro⟩, step68716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19227 : Forces 14 118 10 [1,4,0,7,0,0,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36245⟩, True.intro⟩, step36246⟩, step36247⟩, True.intro⟩, step36248⟩, True.intro⟩, step36249⟩, step36250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36251 : Forces 14 118 11 [1,4,0,7,0,0,0,9,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step36252 : Forces 14 118 11 [1,4,10,7,0,0,0,9,3,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0x6d529492269a2948)] ?_
  decide +kernel

theorem step36253 : Forces 14 118 11 [1,4,0,7,10,0,0,9,3,0,0,6,2] [] Required := by
  refine priced 9997 [(306,p 0x6db35491aa4154c9314418834618830c2),(510,p 0x6db354916a4154c8314398834518828c2),(204,p 0x1b54a52499e318a24418820c2),(409,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step68717 : Forces 14 118 12 [1,4,0,7,0,10,0,9,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68718 : Forces 14 118 12 [1,4,11,7,0,10,0,9,3,0,0,6,2] [] Required := by
  refine priced 137 [(1,p 0x36d9aa48d520a94731320a40c51862883142),(4,p 0x36d9aa48d520a92731118a40c51862883142),(17,p 0x6d7294914a41320e61a3148),(3,p 0xd94a50739c314a)] ?_
  decide +kernel

theorem step68719 : Forces 14 118 12 [1,4,0,7,11,10,0,9,3,0,0,6,2] [] Required := by
  refine priced 5001 [(373,p 0x36d9aa48d520a92730939441c834618830c2),(75,p 0x6d529492641cc2c418820c2)] ?_
  decide +kernel

theorem step151266 : Forces 14 118 14 [1,4,0,7,0,10,11,9,3,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step151267 : Forces 14 118 14 [1,4,13,7,0,10,11,9,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step151268 : Forces 14 118 14 [1,4,0,7,13,10,11,9,3,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step151269 : Forces 14 118 14 [1,4,0,7,0,10,11,9,3,13,0,6,2] [] Required := by
  refine priced 125 [(10,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x6cd5a86ad22d681e31482c418820c2),(3,p 0x365ad42d691a294824418820c2)] ?_
  decide +kernel

theorem step151270 : Forces 14 118 14 [1,4,0,7,0,10,11,9,3,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step115093 : Forces 14 118 13 [1,4,0,7,0,10,11,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step151266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151267⟩, True.intro⟩, step151268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151269⟩, step151270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68720 : Forces 14 118 12 [1,4,0,7,0,10,11,9,3,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step115093
  decide +kernel

theorem step68721 : Forces 14 118 12 [1,4,0,7,0,10,0,9,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab41528e622394834518828c2),(555,p 0x366ad4356916b41524e622394834518828c2),(159,p 0x366ad4356916b41524e62231482c518828c2),(79,p 0xd96b51520e61a294824418820c2),(159,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step151271 : Forces 14 118 14 [1,4,0,7,0,10,0,9,3,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151272 : Forces 14 118 14 [1,4,13,7,0,10,0,9,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step151273 : Forces 14 118 14 [1,4,0,7,13,10,0,9,3,0,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step168772 : Forces 14 118 15 [1,4,0,7,0,10,13,9,3,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168773 : Forces 14 118 15 [1,4,14,7,0,10,13,9,3,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step177901 : Forces 14 118 16 [1,4,0,7,14,10,13,9,3,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177902 : Forces 14 118 16 [1,4,15,7,14,10,13,9,3,0,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step177903 : Forces 14 118 16 [1,4,0,7,14,10,13,9,3,15,11,6,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step168774 : Forces 14 118 15 [1,4,0,7,14,10,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step177901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168775 : Forces 14 118 15 [1,4,0,7,0,10,13,9,3,14,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step151274 : Forces 14 118 14 [1,4,0,7,0,10,13,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step168772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168773⟩, True.intro⟩, step168774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151275 : Forces 14 118 14 [1,4,0,7,0,10,0,9,3,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step115094 : Forces 14 118 13 [1,4,0,7,0,10,0,9,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step151271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151272⟩, True.intro⟩, step151273⟩, True.intro⟩, step151274⟩, True.intro⟩, True.intro⟩, step151275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68722 : Forces 14 118 12 [1,4,0,7,0,10,0,9,3,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step115094
  decide +kernel

theorem step36254 : Forces 14 118 11 [1,4,0,7,0,10,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68718⟩, True.intro⟩, step68719⟩, True.intro⟩, step68720⟩, True.intro⟩, True.intro⟩, step68721⟩, step68722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68723 : Forces 14 118 12 [1,4,0,7,0,0,10,9,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step68724 : Forces 14 118 12 [1,4,11,7,0,0,10,9,3,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step68725 : Forces 14 118 12 [1,4,0,7,11,0,10,9,3,0,0,6,2] [] Required := by
  refine priced 10004 [(652,p 0x36d9aa48b520528e4c9314398834518828c2),(218,p 0x36d9aa48b520528e4c8314398834518828c2),(217,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step151276 : Forces 14 118 14 [1,4,0,7,0,11,10,9,3,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step151277 : Forces 14 118 14 [1,4,13,7,0,11,10,9,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step151278 : Forces 14 118 14 [1,4,0,7,13,11,10,9,3,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0x6db35491aa40a51c528c3c618830c2),(86,p 0xdaa529224418820c2)] ?_
  decide +kernel

theorem step151279 : Forces 14 118 14 [1,4,0,7,0,11,10,9,3,13,0,6,2] [] Required := by
  refine priced 125 [(10,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x6cd5a86ad22d681e31482c418820c2),(3,p 0x365ad42d691a294824418820c2)] ?_
  decide +kernel

theorem step151280 : Forces 14 118 14 [1,4,0,7,0,11,10,9,3,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step115095 : Forces 14 118 13 [1,4,0,7,0,11,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step151276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151277⟩, True.intro⟩, step151278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151279⟩, step151280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68726 : Forces 14 118 12 [1,4,0,7,0,11,10,9,3,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step115095
  decide +kernel

theorem step68727 : Forces 14 118 12 [1,4,0,7,0,0,10,9,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step68728 : Forces 14 118 12 [1,4,0,7,0,0,10,9,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step36255 : Forces 14 118 11 [1,4,0,7,0,0,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68724⟩, True.intro⟩, step68725⟩, step68726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68727⟩, step68728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36256 : Forces 14 118 11 [1,4,0,7,0,0,0,9,3,10,0,6,2] [] Required := by
  refine priced 10001 [(523,p 0x6cd5a86ad235682eaa6414834618830c2),(163,p 0x6cd5a86ad235682a99a31482c518828c2),(115,p 0x1b2d6a2689a294824418820c2),(147,p 0x356b2689a294824418820c2),(114,p 0x356b22696294824418820c2)] ?_
  decide +kernel

theorem step68729 : Forces 14 118 12 [1,4,0,7,0,0,0,9,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step68730 : Forces 14 118 12 [1,4,11,7,0,0,0,9,3,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step68731 : Forces 14 118 12 [1,4,0,7,11,0,0,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step151281 : Forces 14 118 14 [1,4,0,7,0,11,0,9,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151282 : Forces 14 118 14 [1,4,13,7,0,11,0,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step168776 : Forces 14 118 15 [1,4,0,7,13,11,0,9,3,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168777 : Forces 14 118 15 [1,4,14,7,13,11,0,9,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177904 : Forces 14 118 16 [1,4,0,7,13,11,14,9,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177905 : Forces 14 118 16 [1,4,15,7,13,11,14,9,3,0,10,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step177906 : Forces 14 118 16 [1,4,0,7,13,11,14,9,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168778 : Forces 14 118 15 [1,4,0,7,13,11,14,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168779 : Forces 14 118 15 [1,4,0,7,13,11,0,9,3,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step151283 : Forces 14 118 14 [1,4,0,7,13,11,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step168776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168778⟩, True.intro⟩, True.intro⟩, step168779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168780 : Forces 14 118 15 [1,4,0,7,0,11,13,9,3,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168781 : Forces 14 118 15 [1,4,14,7,0,11,13,9,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168782 : Forces 14 118 15 [1,4,0,7,14,11,13,9,3,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step168783 : Forces 14 118 15 [1,4,0,7,0,11,13,9,3,14,10,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step151284 : Forces 14 118 14 [1,4,0,7,0,11,13,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step168780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168781⟩, True.intro⟩, step168782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151285 : Forces 14 118 14 [1,4,0,7,0,11,0,9,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115096 : Forces 14 118 13 [1,4,0,7,0,11,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151282⟩, True.intro⟩, step151283⟩, True.intro⟩, step151284⟩, True.intro⟩, True.intro⟩, step151285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68732 : Forces 14 118 12 [1,4,0,7,0,11,0,9,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step115096
  decide +kernel

theorem step151286 : Forces 14 118 14 [1,4,0,7,0,0,11,9,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step151287 : Forces 14 118 14 [1,4,13,7,0,0,11,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151288 : Forces 14 118 14 [1,4,0,7,13,0,11,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step168784 : Forces 14 118 15 [1,4,0,7,0,13,11,9,3,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168785 : Forces 14 118 15 [1,4,14,7,0,13,11,9,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step177907 : Forces 14 118 16 [1,4,0,7,14,13,11,9,3,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177908 : Forces 14 118 16 [1,4,15,7,14,13,11,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step177909 : Forces 14 118 16 [1,4,0,7,14,13,11,9,3,15,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step168786 : Forces 14 118 15 [1,4,0,7,14,13,11,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step177907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168787 : Forces 14 118 15 [1,4,0,7,0,13,11,9,3,14,10,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step151289 : Forces 14 118 14 [1,4,0,7,0,13,11,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step168784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168785⟩, True.intro⟩, step168786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151290 : Forces 14 118 14 [1,4,0,7,0,0,11,9,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115097 : Forces 14 118 13 [1,4,0,7,0,0,11,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151287⟩, True.intro⟩, step151288⟩, step151289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68733 : Forces 14 118 12 [1,4,0,7,0,0,11,9,3,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step115097
  decide +kernel

theorem step68734 : Forces 14 118 12 [1,4,0,7,0,0,0,9,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step36257 : Forces 14 118 11 [1,4,0,7,0,0,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68730⟩, True.intro⟩, step68731⟩, step68732⟩, step68733⟩, True.intro⟩, True.intro⟩, step68734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19228 : Forces 14 118 10 [1,4,0,7,0,0,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36252⟩, True.intro⟩, step36253⟩, step36254⟩, step36255⟩, True.intro⟩, True.intro⟩, step36256⟩, step36257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19229 : Forces 14 118 10 [1,4,0,7,0,0,0,0,3,9,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0xd9ab50d5a4baaaa2394834518828c2),(334,p 0xd9ab50d5a4baa9a2394834518828c2),(333,p 0xd9ab50d5a4baa99e31482c518828c2)] ?_
  decide +kernel

end Pure14L118
