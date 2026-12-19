import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39791 : Forces 14 118 11 [1,6,0,0,0,0,8,4,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step39792 : Forces 14 118 11 [1,6,10,0,0,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step76215 : Forces 14 118 12 [1,6,0,10,0,0,8,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76216 : Forces 14 118 12 [1,6,11,10,0,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step76217 : Forces 14 118 12 [1,6,0,10,11,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step76218 : Forces 14 118 12 [1,6,0,10,0,11,8,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(167,p 0x36d9aa48d5206a8e294626494834518828c2),(166,p 0x36d9aa48d520528e294626414834518828c2),(1167,p 0xdaa529229481a294824318818c2),(667,p 0x6d529491a29481c318818c2)] ?_
  decide +kernel

theorem step76219 : Forces 14 118 12 [1,6,0,10,0,0,8,4,9,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76220 : Forces 14 118 12 [1,6,0,10,0,0,8,4,9,0,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35491aa40d51c9a6414834518828c2),(2,p 0xa528796294824318818c2),(2,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step39793 : Forces 14 118 11 [1,6,0,10,0,0,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76216⟩, True.intro⟩, step76217⟩, step76218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76219⟩, step76220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76221 : Forces 14 118 12 [1,6,0,0,10,0,8,4,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step76222 : Forces 14 118 12 [1,6,11,0,10,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step76223 : Forces 14 118 12 [1,6,0,11,10,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step76224 : Forces 14 118 12 [1,6,0,0,10,11,8,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step76225 : Forces 14 118 12 [1,6,0,0,10,0,8,4,9,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76226 : Forces 14 118 12 [1,6,0,0,10,0,8,4,9,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51ca92629134518828c2),(1667,p 0x294a0e630b1c318818c2),(238,p 0x52941cc61218c6),(714,p 0x2108)] ?_
  decide +kernel

theorem step39794 : Forces 14 118 11 [1,6,0,0,10,0,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step76221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76222⟩, step76223⟩, True.intro⟩, step76224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76225⟩, step76226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39795 : Forces 14 118 11 [1,6,0,0,0,10,8,4,9,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step39796 : Forces 14 118 11 [1,6,0,0,0,0,8,4,9,10,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39797 : Forces 14 118 11 [1,6,0,0,0,0,8,4,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step21331 : Forces 14 118 10 [1,6,0,0,0,0,8,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39792⟩, step39793⟩, step39794⟩, step39795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39796⟩, step39797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39798 : Forces 14 118 11 [1,6,0,0,0,0,8,4,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step39799 : Forces 14 118 11 [1,6,10,0,0,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c8a258a41842082102)] ?_
  decide +kernel

theorem step76227 : Forces 14 118 12 [1,6,0,10,0,0,8,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76228 : Forces 14 118 12 [1,6,11,10,0,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step156310 : Forces 14 118 14 [1,6,0,10,11,0,8,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156311 : Forces 14 118 14 [1,6,13,10,11,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e4483143188),(834,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step156312 : Forces 14 118 14 [1,6,0,10,11,13,8,4,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step171638 : Forces 14 118 15 [1,6,0,10,11,0,8,4,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step171639 : Forces 14 118 15 [1,6,14,10,11,0,8,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step171640 : Forces 14 118 15 [1,6,0,10,11,14,8,4,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step171641 : Forces 14 118 15 [1,6,0,10,11,0,8,4,13,9,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step156313 : Forces 14 118 14 [1,6,0,10,11,0,8,4,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step171638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171639⟩, True.intro⟩, True.intro⟩, step171640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171642 : Forces 14 118 15 [1,6,0,10,11,0,8,4,0,9,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171643 : Forces 14 118 15 [1,6,14,10,11,0,8,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step171644 : Forces 14 118 15 [1,6,0,10,11,14,8,4,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step171645 : Forces 14 118 15 [1,6,0,10,11,0,8,4,14,9,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156314 : Forces 14 118 14 [1,6,0,10,11,0,8,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step171642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171643⟩, True.intro⟩, True.intro⟩, step171644⟩, True.intro⟩, True.intro⟩, step171645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124100 : Forces 14 118 13 [1,6,0,10,11,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156311⟩, True.intro⟩, True.intro⟩, step156312⟩, True.intro⟩, True.intro⟩, step156313⟩, True.intro⟩, step156314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76229 : Forces 14 118 12 [1,6,0,10,11,0,8,4,0,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124100
  decide +kernel

theorem step76230 : Forces 14 118 12 [1,6,0,10,0,11,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250292722314824418820c2)] ?_
  decide +kernel

theorem step76231 : Forces 14 118 12 [1,6,0,10,0,0,8,4,11,9,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76232 : Forces 14 118 12 [1,6,0,10,0,0,8,4,0,9,11,3,2] [] Required := by
  refine priced 10000 [(303,p 0xd9a940a49c9a241482c518828c2),(1061,p 0xa94940949c89e314824418820c2),(151,p 0xa94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step39800 : Forces 14 118 11 [1,6,0,10,0,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76228⟩, True.intro⟩, step76229⟩, step76230⟩, True.intro⟩, True.intro⟩, step76231⟩, True.intro⟩, step76232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76233 : Forces 14 118 12 [1,6,0,0,10,0,8,4,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step76234 : Forces 14 118 12 [1,6,11,0,10,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step156315 : Forces 14 118 14 [1,6,0,11,10,0,8,4,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171646 : Forces 14 118 15 [1,6,13,11,10,0,8,4,0,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step171647 : Forces 14 118 15 [1,6,13,11,10,14,8,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step179772 : Forces 14 118 16 [1,6,13,11,10,0,8,4,14,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step179773 : Forces 14 118 16 [1,6,13,11,10,15,8,4,14,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step179774 : Forces 14 118 16 [1,6,13,11,10,0,8,4,14,9,15,3,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step171648 : Forces 14 118 15 [1,6,13,11,10,0,8,4,14,9,0,3,2] [] Required := by
  refine splitGap ?_ step179772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171649 : Forces 14 118 15 [1,6,13,11,10,0,8,4,0,9,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step156316 : Forces 14 118 14 [1,6,13,11,10,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step171646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171647⟩, True.intro⟩, True.intro⟩, step171648⟩, True.intro⟩, step171649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156317 : Forces 14 118 14 [1,6,0,11,10,13,8,4,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step156318 : Forces 14 118 14 [1,6,0,11,10,0,8,4,13,9,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step171650 : Forces 14 118 15 [1,6,0,11,10,0,8,4,0,9,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171651 : Forces 14 118 15 [1,6,14,11,10,0,8,4,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171652 : Forces 14 118 15 [1,6,0,11,10,14,8,4,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step171653 : Forces 14 118 15 [1,6,0,11,10,0,8,4,14,9,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step156319 : Forces 14 118 14 [1,6,0,11,10,0,8,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step171650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171651⟩, True.intro⟩, True.intro⟩, step171652⟩, True.intro⟩, True.intro⟩, step171653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124101 : Forces 14 118 13 [1,6,0,11,10,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step156315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156316⟩, True.intro⟩, True.intro⟩, step156317⟩, True.intro⟩, True.intro⟩, step156318⟩, True.intro⟩, step156319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76235 : Forces 14 118 12 [1,6,0,11,10,0,8,4,0,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step124101
  decide +kernel

theorem step76236 : Forces 14 118 12 [1,6,0,0,10,11,8,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(90,p 0x366ad46cd4a06a4e29261492913c618830c2),(541,p 0x1b356a2a5250292712930d2c418820c2),(720,p 0xd9ab515292812938d24418820c2),(181,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step76237 : Forces 14 118 12 [1,6,0,0,10,0,8,4,11,9,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76238 : Forces 14 118 12 [1,6,0,0,10,0,8,4,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c88c628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step39801 : Forces 14 118 11 [1,6,0,0,10,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step76233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76234⟩, step76235⟩, True.intro⟩, step76236⟩, True.intro⟩, True.intro⟩, step76237⟩, True.intro⟩, step76238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39802 : Forces 14 118 11 [1,6,0,0,0,10,8,4,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step39803 : Forces 14 118 11 [1,6,0,0,0,0,8,4,10,9,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39804 : Forces 14 118 11 [1,6,0,0,0,0,8,4,0,9,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525281293913cb24318818c2),(833,p 0x15252812938f2cb24318818c2),(1667,p 0x162108)] ?_
  decide +kernel

theorem step21332 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39799⟩, step39800⟩, step39801⟩, step39802⟩, True.intro⟩, True.intro⟩, step39803⟩, True.intro⟩, step39804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21333 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step21334 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step39805 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step39806 : Forces 14 118 11 [1,6,9,10,0,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x6db294914a41344d18a40a51852882942),(667,p 0x1b6ca52452904d13462902946),(333,p 0x1b5ca52452904d13462902946),(667,p 0x1b5ca52452904d13452902946)] ?_
  decide +kernel

theorem step76239 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step76240 : Forces 14 118 12 [1,6,9,11,10,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x36a94a48a5209a2318a),(2,p 0x36a94a48a52089a318a),(1,p 0x318c)] ?_
  decide +kernel

theorem step156320 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171654 : Forces 14 118 15 [1,6,9,13,10,11,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171655 : Forces 14 118 15 [1,6,9,13,10,11,14,4,8,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step171656 : Forces 14 118 15 [1,6,9,13,10,11,0,4,8,14,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step171657 : Forces 14 118 15 [1,6,9,13,10,11,0,4,8,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step156321 : Forces 14 118 14 [1,6,9,13,10,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171655⟩, True.intro⟩, True.intro⟩, step171656⟩, step171657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156322 : Forces 14 118 14 [1,6,9,0,10,11,13,4,8,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step156323 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156324 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step124102 : Forces 14 118 13 [1,6,9,0,10,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156321⟩, True.intro⟩, True.intro⟩, step156322⟩, True.intro⟩, True.intro⟩, step156323⟩, step156324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76241 : Forces 14 118 12 [1,6,9,0,10,11,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124102
  decide +kernel

theorem step76242 : Forces 14 118 12 [1,6,9,0,10,0,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76243 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,11,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468c41852082902),(869,p 0x3c63182108)] ?_
  decide +kernel

theorem step76244 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39807 : Forces 14 118 11 [1,6,9,0,10,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76240⟩, True.intro⟩, step76241⟩, step76242⟩, True.intro⟩, True.intro⟩, step76243⟩, step76244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76245 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step76246 : Forces 14 118 12 [1,6,9,11,0,10,0,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step156325 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171658 : Forces 14 118 15 [1,6,9,13,11,10,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171659 : Forces 14 118 15 [1,6,9,13,11,10,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step171660 : Forces 14 118 15 [1,6,9,13,11,10,0,4,8,14,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step171661 : Forces 14 118 15 [1,6,9,13,11,10,0,4,8,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step156326 : Forces 14 118 14 [1,6,9,13,11,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171659⟩, True.intro⟩, True.intro⟩, step171660⟩, step171661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156327 : Forces 14 118 14 [1,6,9,0,11,10,13,4,8,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step156328 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step156329 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step124103 : Forces 14 118 13 [1,6,9,0,11,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156326⟩, True.intro⟩, True.intro⟩, step156327⟩, True.intro⟩, True.intro⟩, step156328⟩, step156329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76247 : Forces 14 118 12 [1,6,9,0,11,10,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124103
  decide +kernel

theorem step76248 : Forces 14 118 12 [1,6,9,0,0,10,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76249 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,11,0,3,2] [] Required := by
  refine priced 10001 [(769,p 0x366ad435691ab41524e62268c41852082902),(257,p 0x6ad64c83986922106),(1795,p 0x1ce7162108)] ?_
  decide +kernel

theorem step76250 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39808 : Forces 14 118 11 [1,6,9,0,0,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76246⟩, step76247⟩, True.intro⟩, step76248⟩, True.intro⟩, True.intro⟩, step76249⟩, step76250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39809 : Forces 14 118 11 [1,6,9,0,0,0,10,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step39810 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,10,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a86ad235682a9a268c41852082902),(769,p 0x2d6b226962108),(1539,p 0x1e6962108)] ?_
  decide +kernel

theorem step39811 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21335 : Forces 14 118 10 [1,6,9,0,0,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39806⟩, step39807⟩, step39808⟩, step39809⟩, True.intro⟩, True.intro⟩, step39810⟩, step39811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39812 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step39813 : Forces 14 118 11 [1,6,10,9,0,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x6db294914a41344d18a40a51852882942),(667,p 0x1b6ca52452904d13462902946),(333,p 0x1b5ca52452904d13462902946),(667,p 0x1b5ca52452904d13452902946)] ?_
  decide +kernel

theorem step76251 : Forces 14 118 12 [1,6,0,9,10,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step76252 : Forces 14 118 12 [1,6,11,9,10,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a4133c63143188)] ?_
  decide +kernel

theorem step76253 : Forces 14 118 12 [1,6,0,9,10,11,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step156330 : Forces 14 118 14 [1,6,0,9,10,0,11,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156331 : Forces 14 118 14 [1,6,13,9,10,0,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step156332 : Forces 14 118 14 [1,6,0,9,10,13,11,4,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step156333 : Forces 14 118 14 [1,6,0,9,10,0,11,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156334 : Forces 14 118 14 [1,6,0,9,10,0,11,4,8,0,13,3,2] [] Required := by
  refine priced 10004 [(732,p 0xd9aa48d520528e4c9314418834518828c2),(488,p 0xa528318c24318818c2),(731,p 0x631818c6)] ?_
  decide +kernel

theorem step124104 : Forces 14 118 13 [1,6,0,9,10,0,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156331⟩, True.intro⟩, True.intro⟩, step156332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156333⟩, step156334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76254 : Forces 14 118 12 [1,6,0,9,10,0,11,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124104
  decide +kernel

theorem step76255 : Forces 14 118 12 [1,6,0,9,10,0,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step76256 : Forces 14 118 12 [1,6,0,9,10,0,0,4,8,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step39814 : Forces 14 118 11 [1,6,0,9,10,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76252⟩, True.intro⟩, True.intro⟩, step76253⟩, step76254⟩, True.intro⟩, True.intro⟩, step76255⟩, step76256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76257 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step156335 : Forces 14 118 14 [1,6,11,9,0,10,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step171662 : Forces 14 118 15 [1,6,11,9,13,10,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171663 : Forces 14 118 15 [1,6,11,9,13,10,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step171664 : Forces 14 118 15 [1,6,11,9,13,10,0,4,8,14,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step171665 : Forces 14 118 15 [1,6,11,9,13,10,0,4,8,0,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156336 : Forces 14 118 14 [1,6,11,9,13,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171663⟩, True.intro⟩, True.intro⟩, step171664⟩, step171665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156337 : Forces 14 118 14 [1,6,11,9,0,10,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156338 : Forces 14 118 14 [1,6,11,9,0,10,0,4,8,13,0,3,2] [] Required := by
  refine priced 5001 [(184,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(147,p 0x1b356a1ab48d5a0a92731118a40c51852882942),(257,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step156339 : Forces 14 118 14 [1,6,11,9,0,10,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124105 : Forces 14 118 13 [1,6,11,9,0,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156336⟩, True.intro⟩, step156337⟩, True.intro⟩, True.intro⟩, step156338⟩, step156339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76258 : Forces 14 118 12 [1,6,11,9,0,10,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124105
  decide +kernel

theorem step76259 : Forces 14 118 12 [1,6,0,9,11,10,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step156340 : Forces 14 118 14 [1,6,0,9,0,10,11,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step156341 : Forces 14 118 14 [1,6,13,9,0,10,11,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step156342 : Forces 14 118 14 [1,6,0,9,13,10,11,4,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step156343 : Forces 14 118 14 [1,6,0,9,0,10,11,4,8,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step171666 : Forces 14 118 15 [1,6,0,9,0,10,11,4,8,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step171667 : Forces 14 118 15 [1,6,14,9,0,10,11,4,8,0,13,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step171668 : Forces 14 118 15 [1,6,0,9,14,10,11,4,8,0,13,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step171669 : Forces 14 118 15 [1,6,0,9,0,10,11,4,8,14,13,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step156344 : Forces 14 118 14 [1,6,0,9,0,10,11,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step171666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171667⟩, True.intro⟩, step171668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124106 : Forces 14 118 13 [1,6,0,9,0,10,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156341⟩, True.intro⟩, step156342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156343⟩, step156344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76260 : Forces 14 118 12 [1,6,0,9,0,10,11,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124106
  decide +kernel

theorem step76261 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step156345 : Forces 14 118 14 [1,6,0,9,0,10,0,4,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179775 : Forces 14 118 16 [1,6,13,9,0,10,0,4,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186177 : Forces 14 118 18 [1,6,13,9,15,10,0,4,8,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186178 : Forces 14 118 18 [1,6,13,9,15,10,17,4,8,0,11,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step186179 : Forces 14 118 18 [1,6,13,9,15,10,0,4,8,17,11,3,2] [] Required := by
  refine collision 1 4 9 11 28 ?_
  decide +kernel

theorem step184316 : Forces 14 118 17 [1,6,13,9,15,10,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step186177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186178⟩, True.intro⟩, True.intro⟩, step186179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179776 : Forces 14 118 16 [1,6,13,9,15,10,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184316
  decide +kernel

theorem step179777 : Forces 14 118 16 [1,6,13,9,0,10,15,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step179778 : Forces 14 118 16 [1,6,13,9,0,10,0,4,8,15,11,3,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step171670 : Forces 14 118 15 [1,6,13,9,0,10,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179776⟩, True.intro⟩, step179777⟩, True.intro⟩, True.intro⟩, step179778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156346 : Forces 14 118 14 [1,6,13,9,0,10,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171670
  decide +kernel

theorem step179779 : Forces 14 118 16 [1,6,0,9,13,10,0,4,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179780 : Forces 14 118 16 [1,6,15,9,13,10,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step179781 : Forces 14 118 16 [1,6,0,9,13,10,15,4,8,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step179782 : Forces 14 118 16 [1,6,0,9,13,10,0,4,8,15,11,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step171671 : Forces 14 118 15 [1,6,0,9,13,10,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179781⟩, True.intro⟩, True.intro⟩, step179782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156347 : Forces 14 118 14 [1,6,0,9,13,10,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171671
  decide +kernel

theorem step156348 : Forces 14 118 14 [1,6,0,9,0,10,13,4,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step156349 : Forces 14 118 14 [1,6,0,9,0,10,0,4,8,13,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step124107 : Forces 14 118 13 [1,6,0,9,0,10,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step156345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156346⟩, True.intro⟩, step156347⟩, True.intro⟩, step156348⟩, True.intro⟩, True.intro⟩, step156349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76262 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step124107
  decide +kernel

theorem step39815 : Forces 14 118 11 [1,6,0,9,0,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76258⟩, True.intro⟩, step76259⟩, True.intro⟩, step76260⟩, True.intro⟩, True.intro⟩, step76261⟩, step76262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76263 : Forces 14 118 12 [1,6,0,9,0,0,10,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76264 : Forces 14 118 12 [1,6,11,9,0,0,10,4,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36b94a48a52089a2948),(1,p 0x36a94a48a52089a2948),(1,p 0x36a94a48a5207962948)] ?_
  decide +kernel

theorem step156350 : Forces 14 118 14 [1,6,0,9,11,0,10,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156351 : Forces 14 118 14 [1,6,13,9,11,0,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step156352 : Forces 14 118 14 [1,6,0,9,11,13,10,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(294,p 0x6db35491aa40b51c528c34618830c2),(294,p 0x36d9aa48d520528e34518828c2),(883,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step156353 : Forces 14 118 14 [1,6,0,9,11,0,10,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156354 : Forces 14 118 14 [1,6,0,9,11,0,10,4,8,0,13,3,2] [] Required := by
  refine priced 10004 [(732,p 0xd9aa48d520528e4c9314418834518828c2),(488,p 0xa528318c24318818c2),(731,p 0x631818c6)] ?_
  decide +kernel

theorem step124108 : Forces 14 118 13 [1,6,0,9,11,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156351⟩, True.intro⟩, True.intro⟩, step156352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156353⟩, step156354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76265 : Forces 14 118 12 [1,6,0,9,11,0,10,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124108
  decide +kernel

theorem step76266 : Forces 14 118 12 [1,6,0,9,0,11,10,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9aa48d520628e294626494834618830c2),(385,p 0x36d9aa48d5205a8e294626414834518828c2),(192,p 0xdae529229481a294824418820c2),(962,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step76267 : Forces 14 118 12 [1,6,0,9,0,0,10,4,8,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76268 : Forces 14 118 12 [1,6,0,9,0,0,10,4,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39816 : Forces 14 118 11 [1,6,0,9,0,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76264⟩, True.intro⟩, step76265⟩, step76266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76267⟩, step76268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39817 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,10,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step39818 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,0,10,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a9a231482c518828c2),(1539,p 0x1134529418c6),(1538,p 0x34529418c6)] ?_
  decide +kernel

theorem step21336 : Forces 14 118 10 [1,6,0,9,0,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39813⟩, True.intro⟩, step39814⟩, step39815⟩, step39816⟩, True.intro⟩, True.intro⟩, step39817⟩, step39818⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
