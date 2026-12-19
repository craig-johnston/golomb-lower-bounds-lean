import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21056 : Forces 14 118 10 [1,6,0,0,0,9,4,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0xdb6b94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44d24418820c2),(488,p 0x6db54a4a04a4e3cd24418820c2),(487,p 0x6d75494a04a4e3cb24318818c2),(244,p 0x195494a459218c6)] ?_
  decide +kernel

theorem step39205 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step39206 : Forces 14 118 11 [1,6,10,0,0,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step74784 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74785 : Forces 14 118 12 [1,6,11,10,0,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74786 : Forces 14 118 12 [1,6,0,10,11,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step74787 : Forces 14 118 12 [1,6,0,10,0,11,4,8,9,0,0,3,2] [] Required := by
  refine priced 10000 [(816,p 0x1b6cb524529029472239482c418820c2),(408,p 0xdb6529229481e314824418820c2),(409,p 0x6d529491a294824318818c2),(204,p 0xd94a50529418c6)] ?_
  decide +kernel

theorem step74788 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,11,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74789 : Forces 14 118 12 [1,6,0,10,0,0,4,8,9,0,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35491aa40d51c9a6414834518828c2),(2,p 0xa528796294824318818c2),(2,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step39207 : Forces 14 118 11 [1,6,0,10,0,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74785⟩, True.intro⟩, step74786⟩, step74787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74788⟩, step74789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74790 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step74791 : Forces 14 118 12 [1,6,11,0,10,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step74792 : Forces 14 118 12 [1,6,0,11,10,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step74793 : Forces 14 118 12 [1,6,0,0,10,11,4,8,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step74794 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,11,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x366ad435691ab40d59ca92629134518828c2),(416,p 0xd9ab50d5a4a92628f2c518828c2),(834,p 0x1218c6),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step74795 : Forces 14 118 12 [1,6,0,0,10,0,4,8,9,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51ca92629134518828c2),(1667,p 0x294a0e630b1c318818c2),(238,p 0x52941cc61218c6),(714,p 0x2108)] ?_
  decide +kernel

theorem step39208 : Forces 14 118 11 [1,6,0,0,10,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74791⟩, step74792⟩, True.intro⟩, step74793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74794⟩, step74795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39209 : Forces 14 118 11 [1,6,0,0,0,10,4,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step39210 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,10,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39211 : Forces 14 118 11 [1,6,0,0,0,0,4,8,9,0,10,3,2] [] Required := by
  refine priced 10004 [(460,p 0x366a9235481aa3954d12c518828c2),(115,p 0x14a50f34b24318818c2),(1264,p 0x14a50f2cb24318818c2),(115,p 0x14a50f2c91c318818c2),(690,p 0xa5287962108)] ?_
  decide +kernel

theorem step21057 : Forces 14 118 10 [1,6,0,0,0,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39206⟩, step39207⟩, step39208⟩, step39209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39210⟩, step39211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39212 : Forces 14 118 11 [1,6,0,0,0,0,4,8,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step39213 : Forces 14 118 11 [1,6,10,0,0,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8a94940a49c9a268a41842082102),(555,p 0x6cd5a8a94940a49c89e58a41842082102),(556,p 0x6cd5a8a94940949c89e58841842082102)] ?_
  decide +kernel

theorem step74796 : Forces 14 118 12 [1,6,0,10,0,0,4,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step74797 : Forces 14 118 12 [1,6,11,10,0,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step155350 : Forces 14 118 14 [1,6,0,10,11,0,4,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155351 : Forces 14 118 14 [1,6,13,10,11,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e4483143188),(834,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step155352 : Forces 14 118 14 [1,6,0,10,11,13,4,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155353 : Forces 14 118 14 [1,6,0,10,11,0,4,8,13,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step171050 : Forces 14 118 15 [1,6,0,10,11,0,4,8,0,9,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171051 : Forces 14 118 15 [1,6,14,10,11,0,4,8,0,9,13,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step171052 : Forces 14 118 15 [1,6,0,10,11,14,4,8,0,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171053 : Forces 14 118 15 [1,6,0,10,11,0,4,8,14,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step155354 : Forces 14 118 14 [1,6,0,10,11,0,4,8,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step171050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171051⟩, True.intro⟩, True.intro⟩, step171052⟩, True.intro⟩, True.intro⟩, step171053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122241 : Forces 14 118 13 [1,6,0,10,11,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155351⟩, True.intro⟩, True.intro⟩, step155352⟩, True.intro⟩, True.intro⟩, step155353⟩, True.intro⟩, step155354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74798 : Forces 14 118 12 [1,6,0,10,11,0,4,8,0,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122241
  decide +kernel

theorem step74799 : Forces 14 118 12 [1,6,0,10,0,11,4,8,0,9,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step74800 : Forces 14 118 12 [1,6,0,10,0,0,4,8,11,9,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74801 : Forces 14 118 12 [1,6,0,10,0,0,4,8,0,9,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xa94940949c89e294824418820c2),(1666,p 0x25291a294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step39214 : Forces 14 118 11 [1,6,0,10,0,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74797⟩, True.intro⟩, step74798⟩, step74799⟩, True.intro⟩, True.intro⟩, step74800⟩, True.intro⟩, step74801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74802 : Forces 14 118 12 [1,6,0,0,10,0,4,8,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step74803 : Forces 14 118 12 [1,6,11,0,10,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step155355 : Forces 14 118 14 [1,6,0,11,10,0,4,8,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155356 : Forces 14 118 14 [1,6,13,11,10,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e4483143988),(1,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step155357 : Forces 14 118 14 [1,6,0,11,10,13,4,8,0,9,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155358 : Forces 14 118 14 [1,6,0,11,10,0,4,8,13,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step171054 : Forces 14 118 15 [1,6,0,11,10,0,4,8,0,9,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171055 : Forces 14 118 15 [1,6,14,11,10,0,4,8,0,9,13,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171056 : Forces 14 118 15 [1,6,0,11,10,14,4,8,0,9,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171057 : Forces 14 118 15 [1,6,0,11,10,0,4,8,14,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step155359 : Forces 14 118 14 [1,6,0,11,10,0,4,8,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step171054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171055⟩, True.intro⟩, True.intro⟩, step171056⟩, True.intro⟩, True.intro⟩, step171057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122242 : Forces 14 118 13 [1,6,0,11,10,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155356⟩, True.intro⟩, True.intro⟩, step155357⟩, True.intro⟩, True.intro⟩, step155358⟩, True.intro⟩, step155359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74804 : Forces 14 118 12 [1,6,0,11,10,0,4,8,0,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122242
  decide +kernel

theorem step74805 : Forces 14 118 12 [1,6,0,0,10,11,4,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0xd9ab515292812938d24418820c2),(556,p 0xd9ab515292812938b24318818c2),(277,p 0x18c6)] ?_
  decide +kernel

theorem step74806 : Forces 14 118 12 [1,6,0,0,10,0,4,8,11,9,0,3,2] [] Required := by
  refine priced 10001 [(256,p 0x366ad435691ab40c59ca92629134518828c2),(513,p 0xd9ab50d5a4990628f2c518828c2),(257,p 0xd9ab50b5a4990628d2c418820c2),(1025,p 0x18c6)] ?_
  decide +kernel

theorem step74807 : Forces 14 118 12 [1,6,0,0,10,0,4,8,0,9,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa92940949c88e628b24318818c2),(1,p 0x25291218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step39215 : Forces 14 118 11 [1,6,0,0,10,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74803⟩, step74804⟩, True.intro⟩, step74805⟩, True.intro⟩, True.intro⟩, step74806⟩, True.intro⟩, step74807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39216 : Forces 14 118 11 [1,6,0,0,0,10,4,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8a94940a49c4a4c44f2c418820c2),(333,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(333,p 0x366ad454a4a04a4e3cb24418820c2),(334,p 0x366ad45494a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step39217 : Forces 14 118 11 [1,6,0,0,0,0,4,8,10,9,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39218 : Forces 14 118 11 [1,6,0,0,0,0,4,8,0,9,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525281293913cb24318818c2),(833,p 0x15252812938f2cb24318818c2),(1667,p 0x162108)] ?_
  decide +kernel

theorem step21058 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39213⟩, step39214⟩, step39215⟩, step39216⟩, True.intro⟩, True.intro⟩, step39217⟩, True.intro⟩, step39218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21059 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step21060 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step39219 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step74808 : Forces 14 118 12 [1,6,9,10,0,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step74809 : Forces 14 118 12 [1,6,9,10,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step74810 : Forces 14 118 12 [1,6,9,10,0,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74811 : Forces 14 118 12 [1,6,9,10,0,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step74812 : Forces 14 118 12 [1,6,9,10,0,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step74813 : Forces 14 118 12 [1,6,9,10,0,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39220 : Forces 14 118 11 [1,6,9,10,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74809⟩, step74810⟩, True.intro⟩, step74811⟩, True.intro⟩, step74812⟩, step74813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74814 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74815 : Forces 14 118 12 [1,6,9,11,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0xdb66a9254a41c99062873103186),(385,p 0x36c94a49325071e398a),(384,p 0xdaa52924c941c398c)] ?_
  decide +kernel

theorem step74816 : Forces 14 118 12 [1,6,9,0,10,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74817 : Forces 14 118 12 [1,6,9,0,10,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122243 : Forces 14 118 13 [1,6,9,0,10,0,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122244 : Forces 14 118 13 [1,6,9,12,10,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122245 : Forces 14 118 13 [1,6,9,0,10,12,4,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122246 : Forces 14 118 13 [1,6,9,0,10,0,4,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122247 : Forces 14 118 13 [1,6,9,0,10,0,4,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74818 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122244⟩, True.intro⟩, step122245⟩, True.intro⟩, step122246⟩, True.intro⟩, True.intro⟩, step122247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74819 : Forces 14 118 12 [1,6,9,0,10,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39221 : Forces 14 118 11 [1,6,9,0,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74815⟩, True.intro⟩, step74816⟩, True.intro⟩, step74817⟩, True.intro⟩, step74818⟩, step74819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74820 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step122248 : Forces 14 118 13 [1,6,9,11,0,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step122249 : Forces 14 118 13 [1,6,9,11,12,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step122250 : Forces 14 118 13 [1,6,9,11,0,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step122251 : Forces 14 118 13 [1,6,9,11,0,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step122252 : Forces 14 118 13 [1,6,9,11,0,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74821 : Forces 14 118 12 [1,6,9,11,0,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122249⟩, True.intro⟩, True.intro⟩, step122250⟩, True.intro⟩, step122251⟩, step122252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122253 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122254 : Forces 14 118 13 [1,6,9,12,11,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122255 : Forces 14 118 13 [1,6,9,0,11,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155360 : Forces 14 118 14 [1,6,9,0,11,10,4,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155361 : Forces 14 118 14 [1,6,9,13,11,10,4,0,8,12,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step155362 : Forces 14 118 14 [1,6,9,0,11,10,4,13,8,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step155363 : Forces 14 118 14 [1,6,9,0,11,10,4,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122256 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155362⟩, True.intro⟩, True.intro⟩, step155363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122257 : Forces 14 118 13 [1,6,9,0,11,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74822 : Forces 14 118 12 [1,6,9,0,11,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122255⟩, True.intro⟩, step122256⟩, step122257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74823 : Forces 14 118 12 [1,6,9,0,0,10,4,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122258 : Forces 14 118 13 [1,6,9,0,0,10,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155364 : Forces 14 118 14 [1,6,9,12,0,10,4,0,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155365 : Forces 14 118 14 [1,6,9,12,13,10,4,0,8,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155366 : Forces 14 118 14 [1,6,9,12,0,10,4,13,8,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step155367 : Forces 14 118 14 [1,6,9,12,0,10,4,0,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122259 : Forces 14 118 13 [1,6,9,12,0,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step155364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155365⟩, True.intro⟩, True.intro⟩, step155366⟩, True.intro⟩, True.intro⟩, step155367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155368 : Forces 14 118 14 [1,6,9,0,12,10,4,0,8,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155369 : Forces 14 118 14 [1,6,9,13,12,10,4,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step186687 : Forces 14 118 19 [1,6,9,0,12,10,4,13,8,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186688 : Forces 14 118 19 [1,6,9,18,12,10,4,13,8,11,0,3,2] [] Required := by
  refine collision 0 5 5 10 46 ?_
  decide +kernel

theorem step186689 : Forces 14 118 19 [1,6,9,0,12,10,4,13,8,11,18,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step186102 : Forces 14 118 18 [1,6,9,0,12,10,4,13,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step186687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184195 : Forces 14 118 17 [1,6,9,0,12,10,4,13,8,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186102
  decide +kernel

theorem step179455 : Forces 14 118 16 [1,6,9,0,12,10,4,13,8,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184195
  decide +kernel

theorem step171058 : Forces 14 118 15 [1,6,9,0,12,10,4,13,8,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179455
  decide +kernel

theorem step155370 : Forces 14 118 14 [1,6,9,0,12,10,4,13,8,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step171058
  decide +kernel

theorem step155371 : Forces 14 118 14 [1,6,9,0,12,10,4,0,8,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122260 : Forces 14 118 13 [1,6,9,0,12,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step155368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155370⟩, True.intro⟩, True.intro⟩, step155371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122261 : Forces 14 118 13 [1,6,9,0,0,10,4,12,8,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122262 : Forces 14 118 13 [1,6,9,0,0,10,4,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74824 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122259⟩, step122260⟩, True.intro⟩, True.intro⟩, step122261⟩, True.intro⟩, True.intro⟩, step122262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74825 : Forces 14 118 12 [1,6,9,0,0,10,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39222 : Forces 14 118 11 [1,6,9,0,0,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74821⟩, step74822⟩, True.intro⟩, True.intro⟩, step74823⟩, True.intro⟩, step74824⟩, step74825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74826 : Forces 14 118 12 [1,6,9,0,0,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a278c41852082902),(2,p 0x36d94a48a52089e68841842082102),(2,p 0x6ca52879a2108)] ?_
  decide +kernel

theorem step74827 : Forces 14 118 12 [1,6,9,11,0,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 10000 [(1250,p 0xdb25292294814a3913c52902946),(833,p 0x1b54a52489a2948),(417,p 0x6d529491a294a)] ?_
  decide +kernel

theorem step122263 : Forces 14 118 13 [1,6,9,0,11,0,4,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122264 : Forces 14 118 13 [1,6,9,12,11,0,4,10,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step122265 : Forces 14 118 13 [1,6,9,0,11,12,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step155372 : Forces 14 118 14 [1,6,9,0,11,0,4,10,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155373 : Forces 14 118 14 [1,6,9,13,11,0,4,10,8,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step155374 : Forces 14 118 14 [1,6,9,0,11,13,4,10,8,12,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step155375 : Forces 14 118 14 [1,6,9,0,11,0,4,10,8,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step122266 : Forces 14 118 13 [1,6,9,0,11,0,4,10,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155373⟩, True.intro⟩, step155374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122267 : Forces 14 118 13 [1,6,9,0,11,0,4,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74828 : Forces 14 118 12 [1,6,9,0,11,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122264⟩, True.intro⟩, step122265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122266⟩, step122267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74829 : Forces 14 118 12 [1,6,9,0,0,11,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74830 : Forces 14 118 12 [1,6,9,0,0,0,4,10,8,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a899e58a41842082102)] ?_
  decide +kernel

theorem step74831 : Forces 14 118 12 [1,6,9,0,0,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39223 : Forces 14 118 11 [1,6,9,0,0,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74827⟩, step74828⟩, step74829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74830⟩, step74831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74832 : Forces 14 118 12 [1,6,9,0,0,0,4,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step122268 : Forces 14 118 13 [1,6,9,11,0,0,4,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4d11ca40c51852882942),(2,p 0x366ad454941c89e3148),(2,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step122269 : Forces 14 118 13 [1,6,9,11,12,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122270 : Forces 14 118 13 [1,6,9,11,0,12,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122271 : Forces 14 118 13 [1,6,9,11,0,0,4,12,8,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step122272 : Forces 14 118 13 [1,6,9,11,0,0,4,0,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74833 : Forces 14 118 12 [1,6,9,11,0,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step122268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122269⟩, step122270⟩, True.intro⟩, step122271⟩, True.intro⟩, True.intro⟩, step122272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122273 : Forces 14 118 13 [1,6,9,0,11,0,4,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122274 : Forces 14 118 13 [1,6,9,12,11,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122275 : Forces 14 118 13 [1,6,9,0,11,12,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122276 : Forces 14 118 13 [1,6,9,0,11,0,4,12,8,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122277 : Forces 14 118 13 [1,6,9,0,11,0,4,0,8,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74834 : Forces 14 118 12 [1,6,9,0,11,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step122273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122274⟩, True.intro⟩, step122275⟩, True.intro⟩, step122276⟩, True.intro⟩, True.intro⟩, step122277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74835 : Forces 14 118 12 [1,6,9,0,0,11,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74836 : Forces 14 118 12 [1,6,9,0,0,0,4,11,8,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step74837 : Forces 14 118 12 [1,6,9,0,0,0,4,0,8,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39224 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step74832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74833⟩, step74834⟩, step74835⟩, True.intro⟩, step74836⟩, True.intro⟩, True.intro⟩, step74837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39225 : Forces 14 118 11 [1,6,9,0,0,0,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21061 : Forces 14 118 10 [1,6,9,0,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39220⟩, step39221⟩, step39222⟩, True.intro⟩, step39223⟩, True.intro⟩, step39224⟩, step39225⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
