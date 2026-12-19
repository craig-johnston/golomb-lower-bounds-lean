import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8032 : Forces 13 101 7 [1,0,5,0,0,0,3,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step38457 : Forces 13 101 9 [1,6,5,0,0,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step38458 : Forces 13 101 9 [1,6,5,8,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step80644 : Forces 13 101 10 [1,6,5,0,8,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80645 : Forces 13 101 10 [1,6,5,9,8,0,3,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step80646 : Forces 13 101 10 [1,6,5,0,8,9,3,0,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step80647 : Forces 13 101 10 [1,6,5,0,8,0,3,9,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step80648 : Forces 13 101 10 [1,6,5,0,8,0,3,0,9,4,0,2] [] Required := by
  refine priced 9998 [(312,p 0x3262d431692a520e4c831478c41852082902),(938,p 0x3262d431692a520e44731458a41842082102),(156,p 0x3262d43169264a0e3c731458a41842082102),(781,p 0xc5ac398c)] ?_
  decide +kernel

theorem step80649 : Forces 13 101 10 [1,6,5,0,8,0,3,0,0,4,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38459 : Forces 13 101 9 [1,6,5,0,8,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80645⟩, True.intro⟩, step80646⟩, True.intro⟩, step80647⟩, step80648⟩, True.intro⟩, step80649⟩, True.intro⟩
  decide +kernel

theorem step38460 : Forces 13 101 9 [1,6,5,0,0,8,3,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step38461 : Forces 13 101 9 [1,6,5,0,0,0,3,8,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step38462 : Forces 13 101 9 [1,6,5,0,0,0,3,0,8,4,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step38463 : Forces 13 101 9 [1,6,5,0,0,0,3,0,0,4,8,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step17269 : Forces 13 101 8 [1,6,5,0,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38458⟩, step38459⟩, step38460⟩, True.intro⟩, step38461⟩, step38462⟩, True.intro⟩, step38463⟩, True.intro⟩
  decide +kernel

theorem step8033 : Forces 13 101 7 [1,6,5,0,0,0,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17269
  decide +kernel

theorem step8034 : Forces 13 101 7 [1,0,5,6,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step17270 : Forces 13 101 8 [1,0,5,0,6,0,3,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80650 : Forces 13 101 10 [1,7,5,0,6,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step80651 : Forces 13 101 10 [1,7,5,9,6,0,3,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step80652 : Forces 13 101 10 [1,7,5,0,6,9,3,0,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step80653 : Forces 13 101 10 [1,7,5,0,6,0,3,9,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step80654 : Forces 13 101 10 [1,7,5,0,6,0,3,0,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step80655 : Forces 13 101 10 [1,7,5,0,6,0,3,0,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step38464 : Forces 13 101 9 [1,7,5,0,6,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80651⟩, True.intro⟩, step80652⟩, True.intro⟩, step80653⟩, step80654⟩, True.intro⟩, step80655⟩, True.intro⟩
  decide +kernel

theorem step17271 : Forces 13 101 8 [1,7,5,0,6,0,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step38464
  decide +kernel

theorem step17272 : Forces 13 101 8 [1,0,5,7,6,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e549314418820c31a3082),(104,p 0x64c5a8cb25a0e54931439881cc31a3082),(48,p 0x64c5a8cb25a0e54831439881cc31a3082),(19,p 0x64c5a8cb25a0e44831439881cc3162882),(200,p 0x64c5a8cb25a0e448314318818c3162882),(200,p 0x64c5a8cb2520e448314318818c3162882),(19,p 0x64c5a8cae520e448314318818c3162882),(19,p 0x3262d4657210722398a18c4162882),(57,p 0x19316a32b9083911cc5122082),(38,p 0x19316a32a9083911cc5122082),(19,p 0x19316a2aa90839118c5122082),(915,p 0x19316a2a890838f18c50e1882)] ?_
  decide +kernel

theorem step17273 : Forces 13 101 8 [1,0,5,0,6,7,3,0,0,4,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step38465 : Forces 13 101 9 [1,0,5,0,6,0,3,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38466 : Forces 13 101 9 [1,8,5,0,6,0,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(435,p 0x3262d464a4a0524e44831468a41852082902),(217,p 0x3262d464a4a0524e44831458a41842082102),(652,p 0x3262d454a4a0524e44831458a41842082102),(870,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step38467 : Forces 13 101 9 [1,0,5,8,6,0,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38468 : Forces 13 101 9 [1,0,5,0,6,8,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38469 : Forces 13 101 9 [1,0,5,0,6,0,3,7,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38470 : Forces 13 101 9 [1,0,5,0,6,0,3,7,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17274 : Forces 13 101 8 [1,0,5,0,6,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step38465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38466⟩, True.intro⟩, step38467⟩, True.intro⟩, step38468⟩, True.intro⟩, True.intro⟩, step38469⟩, True.intro⟩, step38470⟩, True.intro⟩
  decide +kernel

theorem step17275 : Forces 13 101 8 [1,0,5,0,6,0,3,0,7,4,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step38471 : Forces 13 101 9 [1,0,5,0,6,0,3,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step38472 : Forces 13 101 9 [1,8,5,0,6,0,3,0,0,4,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step38473 : Forces 13 101 9 [1,0,5,8,6,0,3,0,0,4,7,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step38474 : Forces 13 101 9 [1,0,5,0,6,8,3,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38475 : Forces 13 101 9 [1,0,5,0,6,0,3,8,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38476 : Forces 13 101 9 [1,0,5,0,6,0,3,0,8,4,7,2] [] Required := by
  refine priced 10004 [(313,p 0x64c41c890628f1483162882),(625,p 0x4c941c78e628f14830e1882),(312,p 0x4c941c78e628b14830e1882),(625,p 0x4c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step17276 : Forces 13 101 8 [1,0,5,0,6,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step38471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38472⟩, True.intro⟩, step38473⟩, True.intro⟩, step38474⟩, True.intro⟩, step38475⟩, step38476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8035 : Forces 13 101 7 [1,0,5,0,6,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step17270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17271⟩, True.intro⟩, step17272⟩, True.intro⟩, step17273⟩, True.intro⟩, step17274⟩, step17275⟩, True.intro⟩, step17276⟩, True.intro⟩
  decide +kernel

theorem step8036 : Forces 13 101 7 [1,0,5,0,0,6,3,0,0,4,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step17277 : Forces 13 101 8 [1,0,5,0,0,0,3,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17278 : Forces 13 101 8 [1,7,5,0,0,0,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step17279 : Forces 13 101 8 [1,0,5,7,0,0,3,6,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step38477 : Forces 13 101 9 [1,0,5,0,7,0,3,6,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step38478 : Forces 13 101 9 [1,8,5,0,7,0,3,6,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38479 : Forces 13 101 9 [1,0,5,8,7,0,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step38480 : Forces 13 101 9 [1,0,5,0,7,8,3,6,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step38481 : Forces 13 101 9 [1,0,5,0,7,0,3,6,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step38482 : Forces 13 101 9 [1,0,5,0,7,0,3,6,0,4,8,2] [] Required := by
  refine priced 10000 [(288,p 0xc98940c49c99062911c83162882),(481,p 0xc98940c49c990628f1883162882),(769,p 0x398c10840e1882),(193,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step17280 : Forces 13 101 8 [1,0,5,0,7,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step38477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38478⟩, True.intro⟩, step38479⟩, True.intro⟩, step38480⟩, True.intro⟩, True.intro⟩, step38481⟩, True.intro⟩, step38482⟩, True.intro⟩
  decide +kernel

theorem step17281 : Forces 13 101 8 [1,0,5,0,0,7,3,6,0,4,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step17282 : Forces 13 101 8 [1,0,5,0,0,0,3,6,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17283 : Forces 13 101 8 [1,0,5,0,0,0,3,6,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8037 : Forces 13 101 7 [1,0,5,0,0,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step17277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17278⟩, True.intro⟩, step17279⟩, step17280⟩, step17281⟩, True.intro⟩, True.intro⟩, step17282⟩, True.intro⟩, step17283⟩, True.intro⟩
  decide +kernel

theorem step8038 : Forces 13 101 7 [1,0,5,0,0,0,3,0,6,4,0,2] [] Required := by
  refine priced 10007 [(216,p 0xc98b50c5a4c98839554f1c831e3882),(603,p 0xc98b50c5a4a9483913cb1483122082),(345,p 0xc98b50c5a4990838f3cb1483122082),(431,p 0xc98b50b5a4990838f3c910830e1882)] ?_
  decide +kernel

theorem step17284 : Forces 13 101 8 [1,0,5,0,0,0,3,0,0,4,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step17285 : Forces 13 101 8 [1,7,5,0,0,0,3,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17286 : Forces 13 101 8 [1,0,5,7,0,0,3,0,0,4,6,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step80656 : Forces 13 101 10 [1,0,5,0,7,0,3,0,0,4,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step80657 : Forces 13 101 10 [1,9,5,0,7,0,3,0,0,4,6,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step80658 : Forces 13 101 10 [1,0,5,9,7,0,3,0,0,4,6,2] [] Required := by
  refine priced 10000 [(185,p 0xcb2620e44831441881cc3162882),(278,p 0xcb2620e448314398818c3162882),(185,p 0xcaa520e448314398818c3162882),(185,p 0x655250722398a1cc4162882),(834,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step80659 : Forces 13 101 10 [1,0,5,0,7,9,3,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step80660 : Forces 13 101 10 [1,0,5,0,7,0,3,9,0,4,6,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step80661 : Forces 13 101 10 [1,0,5,0,7,0,3,0,9,4,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38483 : Forces 13 101 9 [1,0,5,0,7,0,3,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step80656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80657⟩, True.intro⟩, step80658⟩, True.intro⟩, step80659⟩, True.intro⟩, step80660⟩, step80661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17287 : Forces 13 101 8 [1,0,5,0,7,0,3,0,0,4,6,2] [] Required := by
  refine advance 10 12 ?_ step38483
  decide +kernel

theorem step17288 : Forces 13 101 8 [1,0,5,0,0,7,3,0,0,4,6,2] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step17289 : Forces 13 101 8 [1,0,5,0,0,0,3,7,0,4,6,2] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step17290 : Forces 13 101 8 [1,0,5,0,0,0,3,0,7,4,6,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step8039 : Forces 13 101 7 [1,0,5,0,0,0,3,0,0,4,6,2] [] Required := by
  refine splitGap ?_ step17284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17285⟩, True.intro⟩, step17286⟩, step17287⟩, step17288⟩, True.intro⟩, step17289⟩, step17290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3109 : Forces 13 101 6 [1,0,5,0,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step8032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8033⟩, True.intro⟩, step8034⟩, step8035⟩, step8036⟩, True.intro⟩, step8037⟩, step8038⟩, True.intro⟩, step8039⟩, True.intro⟩
  decide +kernel

theorem step8040 : Forces 13 101 7 [1,0,0,5,0,0,3,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step38484 : Forces 13 101 9 [1,6,0,5,0,0,3,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38485 : Forces 13 101 9 [1,6,8,5,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step80662 : Forces 13 101 10 [1,6,0,5,8,0,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step80663 : Forces 13 101 10 [1,6,9,5,8,0,3,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step80664 : Forces 13 101 10 [1,6,0,5,8,9,3,0,0,4,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step80665 : Forces 13 101 10 [1,6,0,5,8,0,3,9,0,4,0,2] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a05a4e4c8314418834518828c2),(527,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step80666 : Forces 13 101 10 [1,6,0,5,8,0,3,0,9,4,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step80667 : Forces 13 101 10 [1,6,0,5,8,0,3,0,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step38486 : Forces 13 101 9 [1,6,0,5,8,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80663⟩, True.intro⟩, True.intro⟩, step80664⟩, True.intro⟩, step80665⟩, step80666⟩, True.intro⟩, step80667⟩, True.intro⟩
  decide +kernel

theorem step80668 : Forces 13 101 10 [1,6,0,5,0,8,3,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step80669 : Forces 13 101 10 [1,6,9,5,0,8,3,0,0,4,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8aa6420e21061e2948)] ?_
  decide +kernel

theorem step80670 : Forces 13 101 10 [1,6,0,5,9,8,3,0,0,4,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step141271 : Forces 13 101 11 [1,6,0,5,0,8,3,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141272 : Forces 13 101 11 [1,6,10,5,0,8,3,9,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step141273 : Forces 13 101 11 [1,6,0,5,10,8,3,9,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141274 : Forces 13 101 11 [1,6,0,5,0,8,3,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step141275 : Forces 13 101 11 [1,6,0,5,0,8,3,9,0,4,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step80671 : Forces 13 101 10 [1,6,0,5,0,8,3,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step141271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141272⟩, True.intro⟩, step141273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141274⟩, True.intro⟩, step141275⟩, True.intro⟩
  decide +kernel

theorem step80672 : Forces 13 101 10 [1,6,0,5,0,8,3,0,9,4,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step80673 : Forces 13 101 10 [1,6,0,5,0,8,3,0,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38487 : Forces 13 101 9 [1,6,0,5,0,8,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step80668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80669⟩, True.intro⟩, step80670⟩, True.intro⟩, True.intro⟩, step80671⟩, step80672⟩, True.intro⟩, step80673⟩, True.intro⟩
  decide +kernel

theorem step80674 : Forces 13 101 10 [1,6,0,5,0,0,3,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step80675 : Forces 13 101 10 [1,6,9,5,0,0,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step80676 : Forces 13 101 10 [1,6,0,5,9,0,3,8,0,4,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141276 : Forces 13 101 11 [1,6,0,5,0,9,3,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141277 : Forces 13 101 11 [1,6,10,5,0,9,3,8,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step141278 : Forces 13 101 11 [1,6,0,5,10,9,3,8,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0xc98b519312818938a4984a4a44718838c2),(4,p 0x64c5a8c98940b49c4a4c34518828c2),(7,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141279 : Forces 13 101 11 [1,6,0,5,0,9,3,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step141280 : Forces 13 101 11 [1,6,0,5,0,9,3,8,0,4,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step80677 : Forces 13 101 10 [1,6,0,5,0,9,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step141276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141277⟩, True.intro⟩, step141278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141279⟩, True.intro⟩, step141280⟩, True.intro⟩
  decide +kernel

theorem step80678 : Forces 13 101 10 [1,6,0,5,0,0,3,8,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step80679 : Forces 13 101 10 [1,6,0,5,0,0,3,8,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38488 : Forces 13 101 9 [1,6,0,5,0,0,3,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step80674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80675⟩, True.intro⟩, step80676⟩, step80677⟩, True.intro⟩, True.intro⟩, step80678⟩, True.intro⟩, step80679⟩, True.intro⟩
  decide +kernel

theorem step38489 : Forces 13 101 9 [1,6,0,5,0,0,3,0,8,4,0,2] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d254a41c89e39482c518828c2),(741,p 0x64c5a862d254a41c89e394824418820c2),(370,p 0x64c5a862d254a41c79e394824418820c2)] ?_
  decide +kernel

theorem step80680 : Forces 13 101 10 [1,6,0,5,0,0,3,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step80681 : Forces 13 101 10 [1,6,9,5,0,0,3,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step80682 : Forces 13 101 10 [1,6,0,5,9,0,3,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step80683 : Forces 13 101 10 [1,6,0,5,0,9,3,0,0,4,8,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step80684 : Forces 13 101 10 [1,6,0,5,0,0,3,9,0,4,8,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80685 : Forces 13 101 10 [1,6,0,5,0,0,3,0,9,4,8,2] [] Required := by
  refine priced 9997 [(370,p 0x54a41c89e39482c518828c2),(741,p 0x54a41c89e394824418820c2),(370,p 0x54a41c79e394824418820c2)] ?_
  decide +kernel

theorem step38490 : Forces 13 101 9 [1,6,0,5,0,0,3,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step80680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80681⟩, True.intro⟩, step80682⟩, step80683⟩, True.intro⟩, step80684⟩, step80685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17291 : Forces 13 101 8 [1,6,0,5,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step38484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38485⟩, True.intro⟩, step38486⟩, step38487⟩, True.intro⟩, step38488⟩, step38489⟩, True.intro⟩, step38490⟩, True.intro⟩
  decide +kernel

theorem step8041 : Forces 13 101 7 [1,6,0,5,0,0,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17291
  decide +kernel

theorem step8042 : Forces 13 101 7 [1,0,6,5,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(171,p 0xc98b51964c41caa241481ca3162882),(186,p 0xc98b51964c41c9a239481ca3162882),(586,p 0xc98b51954941c89e394814a3122082),(43,p 0xc98b51544841c89e314814a3122082),(500,p 0x64c5a8aa2420e3cb14a4122082),(185,p 0x64c5a8890838f14a50a1082)] ?_
  decide +kernel

theorem step8043 : Forces 13 101 7 [1,0,0,5,6,0,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(99,p 0xc98b51964c41c99062883105962882),(891,p 0xc98b51954a41c89062873105962882),(99,p 0xc98b51954a41c88e62873105922082),(396,p 0x64c5a8aa2420e3c631438a1082),(347,p 0x192d6a0a1082)] ?_
  decide +kernel

theorem step17292 : Forces 13 101 8 [1,0,0,5,0,6,3,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step141281 : Forces 13 101 11 [1,7,0,5,0,6,3,0,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step141282 : Forces 13 101 11 [1,7,10,5,0,6,3,0,0,4,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step141283 : Forces 13 101 11 [1,7,0,5,10,6,3,0,0,4,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step141284 : Forces 13 101 11 [1,7,0,5,0,6,3,10,0,4,0,2] [] Required := by
  refine priced 10001 [(526,p 0x3262d464a4a0524e25262239482c418820c2),(527,p 0x19316a32525025271e394824418820c2),(526,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step141285 : Forces 13 101 11 [1,7,0,5,0,6,3,0,10,4,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step218937 : Forces 13 101 12 [1,7,0,5,0,6,3,0,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218938 : Forces 13 101 12 [1,7,11,5,0,6,3,0,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step218939 : Forces 13 101 12 [1,7,0,5,11,6,3,0,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step218940 : Forces 13 101 12 [1,7,0,5,0,6,3,11,0,4,10,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step218941 : Forces 13 101 12 [1,7,0,5,0,6,3,0,11,4,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step141286 : Forces 13 101 11 [1,7,0,5,0,6,3,0,0,4,10,2] [] Required := by
  refine splitGap ?_ step218937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218938⟩, True.intro⟩, step218939⟩, True.intro⟩, True.intro⟩, step218940⟩, step218941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80686 : Forces 13 101 10 [1,7,0,5,0,6,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step141281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141282⟩, True.intro⟩, step141283⟩, True.intro⟩, True.intro⟩, step141284⟩, step141285⟩, True.intro⟩, step141286⟩, True.intro⟩
  decide +kernel

theorem step38491 : Forces 13 101 9 [1,7,0,5,0,6,3,0,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step80686
  decide +kernel

theorem step17293 : Forces 13 101 8 [1,7,0,5,0,6,3,0,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step38491
  decide +kernel

theorem step17294 : Forces 13 101 8 [1,0,7,5,0,6,3,0,0,4,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step17295 : Forces 13 101 8 [1,0,0,5,7,6,3,0,0,4,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8cb2620e31061882894108a24082),(29,p 0x64c5a8cb2620e31061282894108a24082),(86,p 0x3262d4659310718830941479e3882),(891,p 0x19316a3299283884184922082),(431,p 0xc98b5134c841c38e1882)] ?_
  decide +kernel

theorem step17296 : Forces 13 101 8 [1,0,0,5,0,6,3,7,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17297 : Forces 13 101 8 [1,0,0,5,0,6,3,0,7,4,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step17298 : Forces 13 101 8 [1,0,0,5,0,6,3,0,0,4,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step8044 : Forces 13 101 7 [1,0,0,5,0,6,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step17292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17293⟩, step17294⟩, True.intro⟩, step17295⟩, True.intro⟩, True.intro⟩, step17296⟩, step17297⟩, True.intro⟩, step17298⟩, True.intro⟩
  decide +kernel

theorem step17299 : Forces 13 101 8 [1,0,0,5,0,0,3,6,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step141287 : Forces 13 101 11 [1,7,0,5,0,0,3,6,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step141288 : Forces 13 101 11 [1,7,10,5,0,0,3,6,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4d11ca40a51852882942),(833,p 0x64c5a8a92940949c89a2948),(833,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step141289 : Forces 13 101 11 [1,7,0,5,10,0,3,6,0,4,0,2] [] Required := by
  refine priced 119 [(1,p 0x3262d464c4a0624e549314418844718838c2),(4,p 0x3262d464c4a05a4e4c8314418834518828c2),(7,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141290 : Forces 13 101 11 [1,7,0,5,0,10,3,6,0,4,0,2] [] Required := by
  refine priced 10002 [(635,p 0x3262d464c4a0624e29262241483c518828c2),(159,p 0x19316a2a525025271e39482c418820c2),(317,p 0x3262d4252916294824418820c2)] ?_
  decide +kernel

theorem step141291 : Forces 13 101 11 [1,7,0,5,0,0,3,6,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step218942 : Forces 13 101 12 [1,7,0,5,0,0,3,6,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218943 : Forces 13 101 12 [1,7,11,5,0,0,3,6,0,4,10,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step218944 : Forces 13 101 12 [1,7,0,5,11,0,3,6,0,4,10,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step218945 : Forces 13 101 12 [1,7,0,5,0,11,3,6,0,4,10,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step218946 : Forces 13 101 12 [1,7,0,5,0,0,3,6,11,4,10,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141292 : Forces 13 101 11 [1,7,0,5,0,0,3,6,0,4,10,2] [] Required := by
  refine splitGap ?_ step218942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218943⟩, True.intro⟩, step218944⟩, step218945⟩, True.intro⟩, True.intro⟩, step218946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80687 : Forces 13 101 10 [1,7,0,5,0,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step141287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141288⟩, True.intro⟩, step141289⟩, step141290⟩, True.intro⟩, True.intro⟩, step141291⟩, True.intro⟩, step141292⟩, True.intro⟩
  decide +kernel

theorem step38492 : Forces 13 101 9 [1,7,0,5,0,0,3,6,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step80687
  decide +kernel

theorem step17300 : Forces 13 101 8 [1,7,0,5,0,0,3,6,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step38492
  decide +kernel

theorem step17301 : Forces 13 101 8 [1,0,7,5,0,0,3,6,0,4,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step17302 : Forces 13 101 8 [1,0,0,5,7,0,3,6,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17303 : Forces 13 101 8 [1,0,0,5,0,7,3,6,0,4,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17304 : Forces 13 101 8 [1,0,0,5,0,0,3,6,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step17305 : Forces 13 101 8 [1,0,0,5,0,0,3,6,0,4,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8045 : Forces 13 101 7 [1,0,0,5,0,0,3,6,0,4,0,2] [] Required := by
  refine splitGap ?_ step17299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17300⟩, step17301⟩, True.intro⟩, step17302⟩, step17303⟩, True.intro⟩, True.intro⟩, step17304⟩, True.intro⟩, step17305⟩, True.intro⟩
  decide +kernel

theorem step8046 : Forces 13 101 7 [1,0,0,5,0,0,3,0,6,4,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8047 : Forces 13 101 7 [1,0,0,5,0,0,3,0,0,4,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a890838f2c529048a1082)] ?_
  decide +kernel

theorem step3110 : Forces 13 101 6 [1,0,0,5,0,0,3,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step8040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8041⟩, step8042⟩, True.intro⟩, step8043⟩, step8044⟩, True.intro⟩, step8045⟩, step8046⟩, True.intro⟩, step8047⟩, True.intro⟩
  decide +kernel

end Pure13L101
