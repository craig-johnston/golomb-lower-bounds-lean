import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7100 : Forces 13 101 7 [1,0,3,0,0,0,0,0,0,4,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594d344f1483162882),(1,p 0x6534d13cd1083122082),(1,p 0x134d13cd14840e1882)] ?_
  decide +kernel

theorem step7101 : Forces 13 101 7 [1,6,3,0,0,0,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7102 : Forces 13 101 7 [1,0,3,6,0,0,0,0,0,4,5,2] [] Required := by
  refine collision 2 4 9 11 9 ?_
  decide +kernel

theorem step34466 : Forces 13 101 9 [1,0,3,0,6,0,0,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step34467 : Forces 13 101 9 [1,8,3,0,6,0,0,0,0,4,5,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34468 : Forces 13 101 9 [1,0,3,8,6,0,0,0,0,4,5,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step34469 : Forces 13 101 9 [1,0,3,0,6,8,0,0,0,4,5,2] [] Required := by
  refine priced 50 [(3,p 0x1955120e610728d1883122082),(6,p 0x194d120e60e728b14830e1882),(2,p 0x9a239ce10840e1882),(6,p 0x4210)] ?_
  decide +kernel

theorem step34470 : Forces 13 101 9 [1,0,3,0,6,0,8,0,0,4,5,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c78e628b14830e1882),(1,p 0x1744841c78e628b14830e1882),(3,p 0x4210)] ?_
  decide +kernel

theorem step132966 : Forces 13 101 11 [1,0,3,0,6,0,0,8,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step132967 : Forces 13 101 11 [1,10,3,0,6,0,0,8,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step132968 : Forces 13 101 11 [1,0,3,10,6,0,0,8,0,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step301535 : Forces 13 101 13 [1,0,3,0,6,10,0,8,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step301536 : Forces 13 101 13 [1,12,3,0,6,10,0,8,0,4,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step301537 : Forces 13 101 13 [1,0,3,12,6,10,0,8,0,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a0b94730939441c820e31a3082),(104,p 0x64c4a0b94730939439c81ce31a3082),(48,p 0x64c4a0b94730839439c81ce31a3082),(19,p 0x64c4a0b90730839439c81ce3162882),(200,p 0x1931282e41cc20e5162882),(200,p 0x1931282a41cc20e5162882),(19,p 0x192d282a41cc20e5162882),(19,p 0x192d282241cc1ce5162882),(57,p 0x192d282241cc1ce5122082),(38,p 0x1929282241cc1ce5122082),(19,p 0xa94941120e6122082),(915,p 0x1494911ce60e1882)] ?_
  decide +kernel

theorem step376211 : Forces 13 101 14 [1,0,3,0,6,10,12,8,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376212 : Forces 13 101 14 [1,13,3,0,6,10,12,8,0,4,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step376213 : Forces 13 101 14 [1,0,3,13,6,10,12,8,0,4,5,2] [] Required := by
  refine collision 2 5 5 7 22 ?_
  decide +kernel

theorem step376214 : Forces 13 101 14 [1,0,3,0,6,10,12,8,13,4,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301538 : Forces 13 101 13 [1,0,3,0,6,10,12,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step376211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376212⟩, True.intro⟩, step376213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301539 : Forces 13 101 13 [1,0,3,0,6,10,0,8,12,4,5,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step209273 : Forces 13 101 12 [1,0,3,0,6,10,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step301535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301536⟩, True.intro⟩, step301537⟩, True.intro⟩, True.intro⟩, step301538⟩, True.intro⟩, step301539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132969 : Forces 13 101 11 [1,0,3,0,6,10,0,8,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step209273
  decide +kernel

theorem step301540 : Forces 13 101 13 [1,0,3,0,6,0,10,8,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301541 : Forces 13 101 13 [1,12,3,0,6,0,10,8,0,4,5,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step301542 : Forces 13 101 13 [1,0,3,12,6,0,10,8,0,4,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step301543 : Forces 13 101 13 [1,0,3,0,6,12,10,8,0,4,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step301544 : Forces 13 101 13 [1,0,3,0,6,0,10,8,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step209274 : Forces 13 101 12 [1,0,3,0,6,0,10,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step301540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301541⟩, True.intro⟩, step301542⟩, True.intro⟩, step301543⟩, True.intro⟩, True.intro⟩, step301544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132970 : Forces 13 101 11 [1,0,3,0,6,0,10,8,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step209274
  decide +kernel

theorem step132971 : Forces 13 101 11 [1,0,3,0,6,0,0,8,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step73571 : Forces 13 101 10 [1,0,3,0,6,0,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step132966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132967⟩, True.intro⟩, step132968⟩, True.intro⟩, step132969⟩, step132970⟩, True.intro⟩, step132971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34471 : Forces 13 101 9 [1,0,3,0,6,0,0,8,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step73571
  decide +kernel

theorem step34472 : Forces 13 101 9 [1,0,3,0,6,0,0,0,8,4,5,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15417 : Forces 13 101 8 [1,0,3,0,6,0,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step34466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34467⟩, True.intro⟩, step34468⟩, True.intro⟩, step34469⟩, step34470⟩, step34471⟩, step34472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7103 : Forces 13 101 7 [1,0,3,0,6,0,0,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step15417
  decide +kernel

theorem step7104 : Forces 13 101 7 [1,0,3,0,0,6,0,0,0,4,5,2] [] Required := by
  refine priced 20 [(1,p 0x32ca641cc44d1883122082),(1,p 0x32aa641cc44d1883122082),(2,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step34473 : Forces 13 101 9 [1,0,3,0,0,0,6,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step34474 : Forces 13 101 9 [1,8,3,0,0,0,6,0,0,4,5,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34475 : Forces 13 101 9 [1,0,3,8,0,0,6,0,0,4,5,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step34476 : Forces 13 101 9 [1,0,3,0,8,0,6,0,0,4,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c41c890628f1883162882),(714,p 0x194c841c88e628b14830e1882),(1072,p 0x1544841c78c628b10830e1882),(714,p 0x4210)] ?_
  decide +kernel

theorem step34477 : Forces 13 101 9 [1,0,3,0,0,8,6,0,0,4,5,2] [] Required := by
  refine priced 16 [(1,p 0x1964b41c4a0c44f1c83162882),(2,p 0xaa2420e34910830e1882)] ?_
  decide +kernel

theorem step34478 : Forces 13 101 9 [1,0,3,0,0,0,6,8,0,4,5,2] [] Required := by
  refine priced 16 [(1,p 0x19312818939344f1c83162882),(1,p 0x14948f34910830e1882),(1,p 0x12948f2c910830e1882),(1,p 0x294a)] ?_
  decide +kernel

theorem step34479 : Forces 13 101 9 [1,0,3,0,0,0,6,0,8,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step15418 : Forces 13 101 8 [1,0,3,0,0,0,6,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step34473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34474⟩, True.intro⟩, step34475⟩, step34476⟩, step34477⟩, True.intro⟩, step34478⟩, step34479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7105 : Forces 13 101 7 [1,0,3,0,0,0,6,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step15418
  decide +kernel

theorem step34480 : Forces 13 101 9 [1,0,3,0,0,0,0,6,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step34481 : Forces 13 101 9 [1,8,3,0,0,0,0,6,0,4,5,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34482 : Forces 13 101 9 [1,0,3,8,0,0,0,6,0,4,5,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step132972 : Forces 13 101 11 [1,0,3,0,8,0,0,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step132973 : Forces 13 101 11 [1,10,3,0,8,0,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step132974 : Forces 13 101 11 [1,0,3,10,8,0,0,6,0,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step301545 : Forces 13 101 13 [1,0,3,0,8,10,0,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step301546 : Forces 13 101 13 [1,12,3,0,8,10,0,6,0,4,5,2] [] Required := by
  refine priced 9999 [(370,p 0x64b4a0890730739468a41842082102),(741,p 0xc9494111ce6122106),(2963,p 0x4a5220e7122106)] ?_
  decide +kernel

theorem step301547 : Forces 13 101 13 [1,0,3,12,8,10,0,6,0,4,5,2] [] Required := by
  refine priced 20 [(2,p 0x1931282641cc20e5162882),(1,p 0x1494911ce60e1882)] ?_
  decide +kernel

theorem step301548 : Forces 13 101 13 [1,0,3,0,8,10,12,6,0,4,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step301549 : Forces 13 101 13 [1,0,3,0,8,10,0,6,12,4,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step209275 : Forces 13 101 12 [1,0,3,0,8,10,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step301545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301546⟩, True.intro⟩, step301547⟩, True.intro⟩, True.intro⟩, step301548⟩, True.intro⟩, step301549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132975 : Forces 13 101 11 [1,0,3,0,8,10,0,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step209275
  decide +kernel

theorem step301550 : Forces 13 101 13 [1,0,3,0,8,0,10,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301551 : Forces 13 101 13 [1,12,3,0,8,0,10,6,0,4,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step301552 : Forces 13 101 13 [1,0,3,12,8,0,10,6,0,4,5,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314318818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step376215 : Forces 13 101 14 [1,0,3,0,8,12,10,6,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376216 : Forces 13 101 14 [1,13,3,0,8,12,10,6,0,4,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step376217 : Forces 13 101 14 [1,0,3,13,8,12,10,6,0,4,5,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step376218 : Forces 13 101 14 [1,0,3,0,8,12,10,6,13,4,5,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301553 : Forces 13 101 13 [1,0,3,0,8,12,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step376215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376216⟩, True.intro⟩, step376217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301554 : Forces 13 101 13 [1,0,3,0,8,0,10,6,12,4,5,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step209276 : Forces 13 101 12 [1,0,3,0,8,0,10,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step301550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301551⟩, True.intro⟩, step301552⟩, True.intro⟩, step301553⟩, True.intro⟩, True.intro⟩, step301554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132976 : Forces 13 101 11 [1,0,3,0,8,0,10,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step209276
  decide +kernel

theorem step132977 : Forces 13 101 11 [1,0,3,0,8,0,0,6,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step73572 : Forces 13 101 10 [1,0,3,0,8,0,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step132972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132973⟩, True.intro⟩, step132974⟩, True.intro⟩, step132975⟩, step132976⟩, True.intro⟩, step132977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34483 : Forces 13 101 9 [1,0,3,0,8,0,0,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step73572
  decide +kernel

theorem step34484 : Forces 13 101 9 [1,0,3,0,0,8,0,6,0,4,5,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step132978 : Forces 13 101 11 [1,0,3,0,0,0,8,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step132979 : Forces 13 101 11 [1,10,3,0,0,0,8,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step132980 : Forces 13 101 11 [1,0,3,10,0,0,8,6,0,4,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c8a2314818a3122082),(2,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step301555 : Forces 13 101 13 [1,0,3,0,10,0,8,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301556 : Forces 13 101 13 [1,12,3,0,10,0,8,6,0,4,5,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step301557 : Forces 13 101 13 [1,0,3,12,10,0,8,6,0,4,5,2] [] Required := by
  refine priced 10000 [(909,p 0x64c4a05a4e448314398818c3162882),(1364,p 0x18c60a1082)] ?_
  decide +kernel

theorem step376219 : Forces 13 101 14 [1,0,3,0,10,12,8,6,0,4,5,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376220 : Forces 13 101 14 [1,13,3,0,10,12,8,6,0,4,5,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step376221 : Forces 13 101 14 [1,0,3,13,10,12,8,6,0,4,5,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step376222 : Forces 13 101 14 [1,0,3,0,10,12,8,6,13,4,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301558 : Forces 13 101 13 [1,0,3,0,10,12,8,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step376219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376220⟩, True.intro⟩, step376221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301559 : Forces 13 101 13 [1,0,3,0,10,0,8,6,12,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step209277 : Forces 13 101 12 [1,0,3,0,10,0,8,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step301555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301556⟩, True.intro⟩, step301557⟩, True.intro⟩, step301558⟩, True.intro⟩, True.intro⟩, step301559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132981 : Forces 13 101 11 [1,0,3,0,10,0,8,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step209277
  decide +kernel

theorem step132982 : Forces 13 101 11 [1,0,3,0,0,10,8,6,0,4,5,2] [] Required := by
  refine priced 10000 [(882,p 0x64c4a0524e44d1883122082),(1177,p 0x4a522c910830e1882),(294,p 0x5922106),(1471,p 0x294a)] ?_
  decide +kernel

theorem step132983 : Forces 13 101 11 [1,0,3,0,0,0,8,6,10,4,5,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step73573 : Forces 13 101 10 [1,0,3,0,0,0,8,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step132978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132979⟩, True.intro⟩, step132980⟩, step132981⟩, step132982⟩, True.intro⟩, True.intro⟩, step132983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34485 : Forces 13 101 9 [1,0,3,0,0,0,8,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step73573
  decide +kernel

theorem step34486 : Forces 13 101 9 [1,0,3,0,0,0,0,6,8,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step15419 : Forces 13 101 8 [1,0,3,0,0,0,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step34480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34481⟩, True.intro⟩, step34482⟩, step34483⟩, step34484⟩, step34485⟩, True.intro⟩, step34486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7106 : Forces 13 101 7 [1,0,3,0,0,0,0,6,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step15419
  decide +kernel

theorem step7107 : Forces 13 101 7 [1,0,3,0,0,0,0,0,6,4,5,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step2850 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step7100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7101⟩, True.intro⟩, step7102⟩, step7103⟩, step7104⟩, step7105⟩, step7106⟩, step7107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2851 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step2852 : Forces 13 101 6 [1,5,3,0,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step2853 : Forces 13 101 6 [1,0,3,5,0,0,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(333,p 0xcb2caa9a239481ca3162882),(223,p 0xcb2aa689e314818a3122082),(222,p 0xcb29a689a314818a3122082),(444,p 0xcb29a689a294814a3122082),(111,p 0xcaa9a289a294814a3122082),(223,p 0xca69a289a294814a3122082),(333,p 0x89e318c)] ?_
  decide +kernel

theorem step15420 : Forces 13 101 8 [1,0,3,0,5,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step15421 : Forces 13 101 8 [1,7,3,0,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x154d13c63182108)] ?_
  decide +kernel

theorem step15422 : Forces 13 101 8 [1,0,3,7,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step34487 : Forces 13 101 9 [1,0,3,0,5,7,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step34488 : Forces 13 101 9 [1,8,3,0,5,7,0,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34489 : Forces 13 101 9 [1,0,3,8,5,7,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step73574 : Forces 13 101 10 [1,0,3,0,5,7,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73575 : Forces 13 101 10 [1,9,3,0,5,7,8,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73576 : Forces 13 101 10 [1,0,3,9,5,7,8,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132984 : Forces 13 101 11 [1,0,3,0,5,7,8,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step132985 : Forces 13 101 11 [1,10,3,0,5,7,8,9,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step132986 : Forces 13 101 11 [1,0,3,10,5,7,8,9,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step209278 : Forces 13 101 12 [1,0,3,0,5,7,8,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209279 : Forces 13 101 12 [1,11,3,0,5,7,8,9,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209280 : Forces 13 101 12 [1,0,3,11,5,7,8,9,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step209281 : Forces 13 101 12 [1,0,3,0,5,7,8,9,10,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step132987 : Forces 13 101 11 [1,0,3,0,5,7,8,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step209278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209279⟩, True.intro⟩, step209280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132988 : Forces 13 101 11 [1,0,3,0,5,7,8,9,0,10,4,2] [] Required := by
  refine priced 10000 [(833,p 0xc94940b14830e1882),(1667,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step73577 : Forces 13 101 10 [1,0,3,0,5,7,8,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step132984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132985⟩, True.intro⟩, step132986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132987⟩, step132988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132989 : Forces 13 101 11 [1,0,3,0,5,7,8,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132990 : Forces 13 101 11 [1,10,3,0,5,7,8,0,9,0,4,2] [] Required := by
  refine priced 10000 [(909,p 0xc98a493250710830841478c41852082902),(4546,p 0xa5284210)] ?_
  decide +kernel

theorem step132991 : Forces 13 101 11 [1,0,3,10,5,7,8,0,9,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step209282 : Forces 13 101 12 [1,0,3,0,5,7,8,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209283 : Forces 13 101 12 [1,11,3,0,5,7,8,10,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209284 : Forces 13 101 12 [1,0,3,11,5,7,8,10,9,0,4,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step209285 : Forces 13 101 12 [1,0,3,0,5,7,8,10,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step132992 : Forces 13 101 11 [1,0,3,0,5,7,8,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step209282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209283⟩, True.intro⟩, step209284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132993 : Forces 13 101 11 [1,0,3,0,5,7,8,0,9,10,4,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step73578 : Forces 13 101 10 [1,0,3,0,5,7,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step132989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132990⟩, True.intro⟩, step132991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132992⟩, True.intro⟩, step132993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73579 : Forces 13 101 10 [1,0,3,0,5,7,8,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34490 : Forces 13 101 9 [1,0,3,0,5,7,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73575⟩, True.intro⟩, step73576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73577⟩, step73578⟩, step73579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73580 : Forces 13 101 10 [1,0,3,0,5,7,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73581 : Forces 13 101 10 [1,9,3,0,5,7,0,8,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73582 : Forces 13 101 10 [1,0,3,9,5,7,0,8,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132994 : Forces 13 101 11 [1,0,3,0,5,7,9,8,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step132995 : Forces 13 101 11 [1,10,3,0,5,7,9,8,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step132996 : Forces 13 101 11 [1,0,3,10,5,7,9,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step209286 : Forces 13 101 12 [1,0,3,0,5,7,9,8,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209287 : Forces 13 101 12 [1,11,3,0,5,7,9,8,10,0,4,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step209288 : Forces 13 101 12 [1,0,3,11,5,7,9,8,10,0,4,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step209289 : Forces 13 101 12 [1,0,3,0,5,7,9,8,10,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step132997 : Forces 13 101 11 [1,0,3,0,5,7,9,8,10,0,4,2] [] Required := by
  refine splitGap ?_ step209286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209287⟩, True.intro⟩, step209288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132998 : Forces 13 101 11 [1,0,3,0,5,7,9,8,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73583 : Forces 13 101 10 [1,0,3,0,5,7,9,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step132994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132995⟩, True.intro⟩, step132996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132997⟩, step132998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132999 : Forces 13 101 11 [1,0,3,0,5,7,0,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step438234 : Forces 13 101 16 [1,10,3,0,5,7,0,8,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438235 : Forces 13 101 16 [1,10,3,15,5,7,0,8,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446479 : Forces 13 101 17 [1,10,3,0,5,7,15,8,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446480 : Forces 13 101 17 [1,10,3,16,5,7,15,8,9,0,4,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step446481 : Forces 13 101 17 [1,10,3,0,5,7,15,8,9,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step438236 : Forces 13 101 16 [1,10,3,0,5,7,15,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step446479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446482 : Forces 13 101 17 [1,10,3,0,5,7,0,8,9,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446483 : Forces 13 101 17 [1,10,3,16,5,7,0,8,9,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step446484 : Forces 13 101 17 [1,10,3,0,5,7,16,8,9,15,4,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step438237 : Forces 13 101 16 [1,10,3,0,5,7,0,8,9,15,4,2] [] Required := by
  refine splitGap ?_ step446482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446483⟩, True.intro⟩, True.intro⟩, step446484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417563 : Forces 13 101 15 [1,10,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step438234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438235⟩, True.intro⟩, True.intro⟩, step438236⟩, True.intro⟩, True.intro⟩, step438237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376223 : Forces 13 101 14 [1,10,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417563
  decide +kernel

theorem step301560 : Forces 13 101 13 [1,10,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376223
  decide +kernel

theorem step209290 : Forces 13 101 12 [1,10,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step301560
  decide +kernel

theorem step133000 : Forces 13 101 11 [1,10,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209290
  decide +kernel

theorem step133001 : Forces 13 101 11 [1,0,3,10,5,7,0,8,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133002 : Forces 13 101 11 [1,0,3,0,5,7,10,8,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133003 : Forces 13 101 11 [1,0,3,0,5,7,0,8,9,10,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73584 : Forces 13 101 10 [1,0,3,0,5,7,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step132999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133000⟩, True.intro⟩, step133001⟩, True.intro⟩, True.intro⟩, step133002⟩, True.intro⟩, True.intro⟩, step133003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133004 : Forces 13 101 11 [1,0,3,0,5,7,0,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133005 : Forces 13 101 11 [1,10,3,0,5,7,0,8,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step133006 : Forces 13 101 11 [1,0,3,10,5,7,0,8,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step209291 : Forces 13 101 12 [1,0,3,0,5,7,10,8,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step209292 : Forces 13 101 12 [1,11,3,0,5,7,10,8,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step209293 : Forces 13 101 12 [1,0,3,11,5,7,10,8,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step209294 : Forces 13 101 12 [1,0,3,0,5,7,10,8,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step133007 : Forces 13 101 11 [1,0,3,0,5,7,10,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step209291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209292⟩, True.intro⟩, step209293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133008 : Forces 13 101 11 [1,0,3,0,5,7,0,8,10,9,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73585 : Forces 13 101 10 [1,0,3,0,5,7,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step133004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133005⟩, True.intro⟩, step133006⟩, True.intro⟩, True.intro⟩, step133007⟩, True.intro⟩, step133008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34491 : Forces 13 101 9 [1,0,3,0,5,7,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73581⟩, True.intro⟩, step73582⟩, True.intro⟩, True.intro⟩, step73583⟩, True.intro⟩, step73584⟩, step73585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73586 : Forces 13 101 10 [1,0,3,0,5,7,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73587 : Forces 13 101 10 [1,9,3,0,5,7,0,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73588 : Forces 13 101 10 [1,0,3,9,5,7,0,0,8,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step133009 : Forces 13 101 11 [1,0,3,0,5,7,9,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438238 : Forces 13 101 16 [1,10,3,0,5,7,9,0,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438239 : Forces 13 101 16 [1,10,3,15,5,7,9,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449828 : Forces 13 101 18 [1,10,3,0,5,7,9,15,8,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449829 : Forces 13 101 18 [1,10,3,17,5,7,9,15,8,0,4,2] [] Required := by
  refine collision 2 6 6 9 32 ?_
  decide +kernel

theorem step449830 : Forces 13 101 18 [1,10,3,0,5,7,9,15,8,17,4,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step446485 : Forces 13 101 17 [1,10,3,0,5,7,9,15,8,0,4,2] [] Required := by
  refine splitGap ?_ step449828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438240 : Forces 13 101 16 [1,10,3,0,5,7,9,15,8,0,4,2] [] Required := by
  refine advance 5 7 ?_ step446485
  decide +kernel

theorem step438241 : Forces 13 101 16 [1,10,3,0,5,7,9,0,8,15,4,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step417564 : Forces 13 101 15 [1,10,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step438238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438240⟩, True.intro⟩, step438241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376224 : Forces 13 101 14 [1,10,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417564
  decide +kernel

theorem step301561 : Forces 13 101 13 [1,10,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376224
  decide +kernel

theorem step209295 : Forces 13 101 12 [1,10,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step301561
  decide +kernel

theorem step133010 : Forces 13 101 11 [1,10,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209295
  decide +kernel

theorem step133011 : Forces 13 101 11 [1,0,3,10,5,7,9,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209296 : Forces 13 101 12 [1,0,3,0,5,7,9,10,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209297 : Forces 13 101 12 [1,11,3,0,5,7,9,10,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step209298 : Forces 13 101 12 [1,0,3,11,5,7,9,10,8,0,4,2] [] Required := by
  refine collision 2 5 6 8 19 ?_
  decide +kernel

theorem step209299 : Forces 13 101 12 [1,0,3,0,5,7,9,10,8,11,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step133012 : Forces 13 101 11 [1,0,3,0,5,7,9,10,8,0,4,2] [] Required := by
  refine splitGap ?_ step209296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209297⟩, True.intro⟩, step209298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133013 : Forces 13 101 11 [1,0,3,0,5,7,9,0,8,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73589 : Forces 13 101 10 [1,0,3,0,5,7,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133010⟩, True.intro⟩, step133011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133012⟩, True.intro⟩, step133013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133014 : Forces 13 101 11 [1,0,3,0,5,7,0,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step438242 : Forces 13 101 16 [1,10,3,0,5,7,0,9,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438243 : Forces 13 101 16 [1,10,3,15,5,7,0,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446486 : Forces 13 101 17 [1,10,3,0,5,7,15,9,8,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446487 : Forces 13 101 17 [1,10,3,16,5,7,15,9,8,0,4,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step446488 : Forces 13 101 17 [1,10,3,0,5,7,15,9,8,16,4,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step438244 : Forces 13 101 16 [1,10,3,0,5,7,15,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step446486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446489 : Forces 13 101 17 [1,10,3,0,5,7,0,9,8,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446490 : Forces 13 101 17 [1,10,3,16,5,7,0,9,8,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step446491 : Forces 13 101 17 [1,10,3,0,5,7,16,9,8,15,4,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step438245 : Forces 13 101 16 [1,10,3,0,5,7,0,9,8,15,4,2] [] Required := by
  refine splitGap ?_ step446489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446490⟩, True.intro⟩, True.intro⟩, step446491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417565 : Forces 13 101 15 [1,10,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step438242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438243⟩, True.intro⟩, True.intro⟩, step438244⟩, True.intro⟩, True.intro⟩, step438245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376225 : Forces 13 101 14 [1,10,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417565
  decide +kernel

theorem step301562 : Forces 13 101 13 [1,10,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376225
  decide +kernel

theorem step209300 : Forces 13 101 12 [1,10,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step301562
  decide +kernel

theorem step133015 : Forces 13 101 11 [1,10,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209300
  decide +kernel

theorem step133016 : Forces 13 101 11 [1,0,3,10,5,7,0,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133017 : Forces 13 101 11 [1,0,3,0,5,7,10,9,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step133018 : Forces 13 101 11 [1,0,3,0,5,7,0,9,8,10,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73590 : Forces 13 101 10 [1,0,3,0,5,7,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133015⟩, True.intro⟩, step133016⟩, True.intro⟩, True.intro⟩, step133017⟩, True.intro⟩, True.intro⟩, step133018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73591 : Forces 13 101 10 [1,0,3,0,5,7,0,0,8,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step34492 : Forces 13 101 9 [1,0,3,0,5,7,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73587⟩, True.intro⟩, step73588⟩, True.intro⟩, True.intro⟩, step73589⟩, step73590⟩, True.intro⟩, step73591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34493 : Forces 13 101 9 [1,0,3,0,5,7,0,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step15423 : Forces 13 101 8 [1,0,3,0,5,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34488⟩, True.intro⟩, step34489⟩, True.intro⟩, True.intro⟩, step34490⟩, step34491⟩, step34492⟩, step34493⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
