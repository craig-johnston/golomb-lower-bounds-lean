import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27661 : Forces 14 118 11 [1,3,0,0,5,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27662 : Forces 14 118 11 [1,3,10,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27663 : Forces 14 118 11 [1,3,0,10,5,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27664 : Forces 14 118 11 [1,3,0,0,5,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step51214 : Forces 14 118 12 [1,3,0,0,5,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step51215 : Forces 14 118 12 [1,3,11,0,5,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90018 : Forces 14 118 13 [1,3,0,11,5,0,9,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step90019 : Forces 14 118 13 [1,3,12,11,5,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90020 : Forces 14 118 13 [1,3,0,11,5,12,9,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step161394 : Forces 14 118 15 [1,3,0,11,5,0,9,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161395 : Forces 14 118 15 [1,3,14,11,5,0,9,10,12,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904473143188),(3,p 0x318c)] ?_
  decide +kernel

theorem step161396 : Forces 14 118 15 [1,3,0,11,5,14,9,10,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161397 : Forces 14 118 15 [1,3,0,11,5,0,9,10,12,14,7,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step134468 : Forces 14 118 14 [1,3,0,11,5,0,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step161394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161395⟩, True.intro⟩, True.intro⟩, step161396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90021 : Forces 14 118 13 [1,3,0,11,5,0,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134468
  decide +kernel

theorem step90022 : Forces 14 118 13 [1,3,0,11,5,0,9,10,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51216 : Forces 14 118 12 [1,3,0,11,5,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step90018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90019⟩, True.intro⟩, True.intro⟩, step90020⟩, True.intro⟩, True.intro⟩, step90021⟩, step90022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51217 : Forces 14 118 12 [1,3,0,0,5,11,9,10,0,0,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x6d5252812938d1c318818c2),(2666,p 0x2e992940b1c318818c2),(1334,p 0x5494a42908)] ?_
  decide +kernel

theorem step90023 : Forces 14 118 13 [1,3,0,0,5,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90024 : Forces 14 118 13 [1,3,12,0,5,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161398 : Forces 14 118 15 [1,3,0,12,5,0,9,10,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161399 : Forces 14 118 15 [1,3,14,12,5,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step161400 : Forces 14 118 15 [1,3,0,12,5,14,9,10,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161401 : Forces 14 118 15 [1,3,0,12,5,0,9,10,11,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step134469 : Forces 14 118 14 [1,3,0,12,5,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161399⟩, True.intro⟩, True.intro⟩, step161400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90025 : Forces 14 118 13 [1,3,0,12,5,0,9,10,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134469
  decide +kernel

theorem step90026 : Forces 14 118 13 [1,3,0,0,5,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step90027 : Forces 14 118 13 [1,3,0,0,5,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51218 : Forces 14 118 12 [1,3,0,0,5,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step90023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90024⟩, step90025⟩, True.intro⟩, step90026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51219 : Forces 14 118 12 [1,3,0,0,5,0,9,10,0,11,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0xd96940a49c890628f2c518828c2),(1111,p 0x5494a078c628b1c318818c2),(277,p 0x94a468c628b1c318818c2),(834,p 0x12948d18c51618c6)] ?_
  decide +kernel

theorem step27665 : Forces 14 118 11 [1,3,0,0,5,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step51214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51215⟩, step51216⟩, True.intro⟩, step51217⟩, True.intro⟩, True.intro⟩, step51218⟩, step51219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51220 : Forces 14 118 12 [1,3,0,0,5,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step51221 : Forces 14 118 12 [1,3,11,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90028 : Forces 14 118 13 [1,3,0,11,5,0,9,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step90029 : Forces 14 118 13 [1,3,12,11,5,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90030 : Forces 14 118 13 [1,3,0,11,5,12,9,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step161402 : Forces 14 118 15 [1,3,0,11,5,0,9,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161403 : Forces 14 118 15 [1,3,14,11,5,0,9,12,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904473143188),(3,p 0x318c)] ?_
  decide +kernel

theorem step185005 : Forces 14 118 18 [1,3,0,11,5,14,9,12,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185006 : Forces 14 118 18 [1,3,17,11,5,14,9,12,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step185007 : Forces 14 118 18 [1,3,0,11,5,14,9,12,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180988 : Forces 14 118 17 [1,3,0,11,5,14,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174077 : Forces 14 118 16 [1,3,0,11,5,14,9,12,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180988
  decide +kernel

theorem step161404 : Forces 14 118 15 [1,3,0,11,5,14,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174077
  decide +kernel

theorem step161405 : Forces 14 118 15 [1,3,0,11,5,0,9,12,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134470 : Forces 14 118 14 [1,3,0,11,5,0,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161403⟩, True.intro⟩, True.intro⟩, step161404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90031 : Forces 14 118 13 [1,3,0,11,5,0,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134470
  decide +kernel

theorem step90032 : Forces 14 118 13 [1,3,0,11,5,0,9,0,10,12,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step51222 : Forces 14 118 12 [1,3,0,11,5,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90029⟩, True.intro⟩, True.intro⟩, step90030⟩, True.intro⟩, step90031⟩, True.intro⟩, step90032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90033 : Forces 14 118 13 [1,3,0,0,5,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step90034 : Forces 14 118 13 [1,3,12,0,5,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161406 : Forces 14 118 15 [1,3,0,12,5,11,9,0,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161407 : Forces 14 118 15 [1,3,14,12,5,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step186444 : Forces 14 118 19 [1,3,0,12,5,11,9,14,10,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186445 : Forces 14 118 19 [1,3,18,12,5,11,9,14,10,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step186446 : Forces 14 118 19 [1,3,0,12,5,11,9,14,10,18,7,6,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step185008 : Forces 14 118 18 [1,3,0,12,5,11,9,14,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step186444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180989 : Forces 14 118 17 [1,3,0,12,5,11,9,14,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step185008
  decide +kernel

theorem step174078 : Forces 14 118 16 [1,3,0,12,5,11,9,14,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step180989
  decide +kernel

theorem step161408 : Forces 14 118 15 [1,3,0,12,5,11,9,14,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174078
  decide +kernel

theorem step161409 : Forces 14 118 15 [1,3,0,12,5,11,9,0,10,14,7,6,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step134471 : Forces 14 118 14 [1,3,0,12,5,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161408⟩, True.intro⟩, step161409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90035 : Forces 14 118 13 [1,3,0,12,5,11,9,0,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134471
  decide +kernel

theorem step161410 : Forces 14 118 15 [1,3,0,0,5,11,9,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161411 : Forces 14 118 15 [1,3,14,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185009 : Forces 14 118 18 [1,3,0,14,5,11,9,12,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185010 : Forces 14 118 18 [1,3,17,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 31 ?_
  decide +kernel

theorem step185011 : Forces 14 118 18 [1,3,0,14,5,11,9,12,10,17,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step180990 : Forces 14 118 17 [1,3,0,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step185009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174079 : Forces 14 118 16 [1,3,0,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step180990
  decide +kernel

theorem step161412 : Forces 14 118 15 [1,3,0,14,5,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174079
  decide +kernel

theorem step161413 : Forces 14 118 15 [1,3,0,0,5,11,9,12,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134472 : Forces 14 118 14 [1,3,0,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161411⟩, step161412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90036 : Forces 14 118 13 [1,3,0,0,5,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134472
  decide +kernel

theorem step90037 : Forces 14 118 13 [1,3,0,0,5,11,9,0,10,12,7,6,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step51223 : Forces 14 118 12 [1,3,0,0,5,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90034⟩, step90035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90036⟩, True.intro⟩, step90037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90038 : Forces 14 118 13 [1,3,0,0,5,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90039 : Forces 14 118 13 [1,3,12,0,5,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161414 : Forces 14 118 15 [1,3,0,12,5,0,9,11,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161415 : Forces 14 118 15 [1,3,14,12,5,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step180991 : Forces 14 118 17 [1,3,0,12,5,14,9,11,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180992 : Forces 14 118 17 [1,3,16,12,5,14,9,11,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step180993 : Forces 14 118 17 [1,3,0,12,5,14,9,11,10,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174080 : Forces 14 118 16 [1,3,0,12,5,14,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step180991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161416 : Forces 14 118 15 [1,3,0,12,5,14,9,11,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174080
  decide +kernel

theorem step161417 : Forces 14 118 15 [1,3,0,12,5,0,9,11,10,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step134473 : Forces 14 118 14 [1,3,0,12,5,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161415⟩, True.intro⟩, True.intro⟩, step161416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90040 : Forces 14 118 13 [1,3,0,12,5,0,9,11,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134473
  decide +kernel

theorem step90041 : Forces 14 118 13 [1,3,0,0,5,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step90042 : Forces 14 118 13 [1,3,0,0,5,0,9,11,10,12,7,6,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step51224 : Forces 14 118 12 [1,3,0,0,5,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90039⟩, step90040⟩, True.intro⟩, step90041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51225 : Forces 14 118 12 [1,3,0,0,5,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27666 : Forces 14 118 11 [1,3,0,0,5,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step51220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51221⟩, step51222⟩, True.intro⟩, step51223⟩, True.intro⟩, step51224⟩, True.intro⟩, step51225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27667 : Forces 14 118 11 [1,3,0,0,5,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14467 : Forces 14 118 10 [1,3,0,0,5,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27662⟩, step27663⟩, True.intro⟩, step27664⟩, True.intro⟩, step27665⟩, step27666⟩, step27667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27668 : Forces 14 118 11 [1,3,0,0,5,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step27669 : Forces 14 118 11 [1,3,10,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27670 : Forces 14 118 11 [1,3,0,10,5,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27671 : Forces 14 118 11 [1,3,0,0,5,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step51226 : Forces 14 118 12 [1,3,0,0,5,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step51227 : Forces 14 118 12 [1,3,11,0,5,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90043 : Forces 14 118 13 [1,3,0,11,5,0,10,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step90044 : Forces 14 118 13 [1,3,12,11,5,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90045 : Forces 14 118 13 [1,3,0,11,5,12,10,9,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step161418 : Forces 14 118 15 [1,3,0,11,5,0,10,9,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161419 : Forces 14 118 15 [1,3,14,11,5,0,10,9,12,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48b520528e4c83143188),(1,p 0x1529491a318a),(3,p 0x294a1a318a)] ?_
  decide +kernel

theorem step161420 : Forces 14 118 15 [1,3,0,11,5,14,10,9,12,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161421 : Forces 14 118 15 [1,3,0,11,5,0,10,9,12,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step134474 : Forces 14 118 14 [1,3,0,11,5,0,10,9,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step161418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161419⟩, True.intro⟩, True.intro⟩, step161420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90046 : Forces 14 118 13 [1,3,0,11,5,0,10,9,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134474
  decide +kernel

theorem step90047 : Forces 14 118 13 [1,3,0,11,5,0,10,9,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51228 : Forces 14 118 12 [1,3,0,11,5,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step90043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90044⟩, True.intro⟩, True.intro⟩, step90045⟩, True.intro⟩, True.intro⟩, step90046⟩, step90047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51229 : Forces 14 118 12 [1,3,0,0,5,11,10,9,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step90048 : Forces 14 118 13 [1,3,0,0,5,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90049 : Forces 14 118 13 [1,3,12,0,5,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161422 : Forces 14 118 15 [1,3,0,12,5,0,10,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161423 : Forces 14 118 15 [1,3,14,12,5,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step161424 : Forces 14 118 15 [1,3,0,12,5,14,10,9,11,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161425 : Forces 14 118 15 [1,3,0,12,5,0,10,9,11,14,7,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step134475 : Forces 14 118 14 [1,3,0,12,5,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161423⟩, True.intro⟩, True.intro⟩, step161424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90050 : Forces 14 118 13 [1,3,0,12,5,0,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134475
  decide +kernel

theorem step161426 : Forces 14 118 15 [1,3,0,0,5,12,10,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161427 : Forces 14 118 15 [1,3,14,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161428 : Forces 14 118 15 [1,3,0,14,5,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step161429 : Forces 14 118 15 [1,3,0,0,5,12,10,9,11,14,7,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step134476 : Forces 14 118 14 [1,3,0,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step161426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161427⟩, step161428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90051 : Forces 14 118 13 [1,3,0,0,5,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134476
  decide +kernel

theorem step90052 : Forces 14 118 13 [1,3,0,0,5,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step51230 : Forces 14 118 12 [1,3,0,0,5,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step90048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90049⟩, step90050⟩, True.intro⟩, step90051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51231 : Forces 14 118 12 [1,3,0,0,5,0,10,9,0,11,7,6,2] [] Required := by
  refine priced 10004 [(556,p 0xd96940a49c890628f2c518828c2),(1111,p 0x5494a078c628b1c318818c2),(277,p 0x94a468c628b1c318818c2),(834,p 0x12948d18c51618c6)] ?_
  decide +kernel

theorem step27672 : Forces 14 118 11 [1,3,0,0,5,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step51226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51227⟩, step51228⟩, True.intro⟩, step51229⟩, True.intro⟩, True.intro⟩, step51230⟩, step51231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51232 : Forces 14 118 12 [1,3,0,0,5,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step51233 : Forces 14 118 12 [1,3,11,0,5,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90053 : Forces 14 118 13 [1,3,0,11,5,0,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step90054 : Forces 14 118 13 [1,3,12,11,5,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90055 : Forces 14 118 13 [1,3,0,11,5,12,0,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step161430 : Forces 14 118 15 [1,3,0,11,5,0,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161431 : Forces 14 118 15 [1,3,14,11,5,0,12,9,10,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48b520528e4c83143188),(1,p 0x1529491a318a),(3,p 0x294a1a318a)] ?_
  decide +kernel

theorem step161432 : Forces 14 118 15 [1,3,0,11,5,14,12,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161433 : Forces 14 118 15 [1,3,0,11,5,0,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134477 : Forces 14 118 14 [1,3,0,11,5,0,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161431⟩, True.intro⟩, True.intro⟩, step161432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90056 : Forces 14 118 13 [1,3,0,11,5,0,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134477
  decide +kernel

theorem step90057 : Forces 14 118 13 [1,3,0,11,5,0,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51234 : Forces 14 118 12 [1,3,0,11,5,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90054⟩, True.intro⟩, True.intro⟩, step90055⟩, step90056⟩, True.intro⟩, True.intro⟩, step90057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90058 : Forces 14 118 13 [1,3,0,0,5,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90059 : Forces 14 118 13 [1,3,12,0,5,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90060 : Forces 14 118 13 [1,3,0,12,5,11,0,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step161434 : Forces 14 118 15 [1,3,0,0,5,11,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161435 : Forces 14 118 15 [1,3,14,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step161436 : Forces 14 118 15 [1,3,0,14,5,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161437 : Forces 14 118 15 [1,3,0,0,5,11,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134478 : Forces 14 118 14 [1,3,0,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161435⟩, step161436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90061 : Forces 14 118 13 [1,3,0,0,5,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134478
  decide +kernel

theorem step90062 : Forces 14 118 13 [1,3,0,0,5,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51235 : Forces 14 118 12 [1,3,0,0,5,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90059⟩, step90060⟩, True.intro⟩, True.intro⟩, step90061⟩, True.intro⟩, True.intro⟩, step90062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90063 : Forces 14 118 13 [1,3,0,0,5,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90064 : Forces 14 118 13 [1,3,12,0,5,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161438 : Forces 14 118 15 [1,3,0,12,5,0,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161439 : Forces 14 118 15 [1,3,14,12,5,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step161440 : Forces 14 118 15 [1,3,0,12,5,14,11,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161441 : Forces 14 118 15 [1,3,0,12,5,0,11,9,10,14,7,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step134479 : Forces 14 118 14 [1,3,0,12,5,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161439⟩, True.intro⟩, True.intro⟩, step161440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90065 : Forces 14 118 13 [1,3,0,12,5,0,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134479
  decide +kernel

theorem step161442 : Forces 14 118 15 [1,3,0,0,5,12,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161443 : Forces 14 118 15 [1,3,14,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161444 : Forces 14 118 15 [1,3,0,14,5,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161445 : Forces 14 118 15 [1,3,0,0,5,12,11,9,10,14,7,6,2] [] Required := by
  refine collision 4 8 8 12 37 ?_
  decide +kernel

theorem step134480 : Forces 14 118 14 [1,3,0,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161443⟩, step161444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90066 : Forces 14 118 13 [1,3,0,0,5,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134480
  decide +kernel

theorem step90067 : Forces 14 118 13 [1,3,0,0,5,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51236 : Forces 14 118 12 [1,3,0,0,5,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step90063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90064⟩, step90065⟩, True.intro⟩, step90066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51237 : Forces 14 118 12 [1,3,0,0,5,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27673 : Forces 14 118 11 [1,3,0,0,5,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step51232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51233⟩, step51234⟩, True.intro⟩, step51235⟩, step51236⟩, True.intro⟩, True.intro⟩, step51237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27674 : Forces 14 118 11 [1,3,0,0,5,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x1b2d2826890628f2c518828c2),(834,p 0x1525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step14468 : Forces 14 118 10 [1,3,0,0,5,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27669⟩, step27670⟩, True.intro⟩, step27671⟩, step27672⟩, True.intro⟩, step27673⟩, step27674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27675 : Forces 14 118 11 [1,3,0,0,5,0,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step27676 : Forces 14 118 11 [1,3,10,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27677 : Forces 14 118 11 [1,3,0,10,5,0,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27678 : Forces 14 118 11 [1,3,0,0,5,10,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step51238 : Forces 14 118 12 [1,3,0,0,5,0,10,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step51239 : Forces 14 118 12 [1,3,11,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90068 : Forces 14 118 13 [1,3,0,11,5,0,10,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step90069 : Forces 14 118 13 [1,3,12,11,5,0,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90070 : Forces 14 118 13 [1,3,0,11,5,12,10,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step161446 : Forces 14 118 15 [1,3,0,11,5,0,10,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161447 : Forces 14 118 15 [1,3,14,11,5,0,10,12,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904473143188),(3,p 0x318c)] ?_
  decide +kernel

theorem step185012 : Forces 14 118 18 [1,3,0,11,5,14,10,12,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185013 : Forces 14 118 18 [1,3,17,11,5,14,10,12,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185014 : Forces 14 118 18 [1,3,0,11,5,14,10,12,9,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180994 : Forces 14 118 17 [1,3,0,11,5,14,10,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174081 : Forces 14 118 16 [1,3,0,11,5,14,10,12,9,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180994
  decide +kernel

theorem step161448 : Forces 14 118 15 [1,3,0,11,5,14,10,12,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174081
  decide +kernel

theorem step161449 : Forces 14 118 15 [1,3,0,11,5,0,10,12,9,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step134481 : Forces 14 118 14 [1,3,0,11,5,0,10,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161447⟩, True.intro⟩, True.intro⟩, step161448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90071 : Forces 14 118 13 [1,3,0,11,5,0,10,12,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134481
  decide +kernel

theorem step90072 : Forces 14 118 13 [1,3,0,11,5,0,10,0,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step51240 : Forces 14 118 12 [1,3,0,11,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90069⟩, True.intro⟩, True.intro⟩, step90070⟩, True.intro⟩, step90071⟩, True.intro⟩, step90072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90073 : Forces 14 118 13 [1,3,0,0,5,11,10,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step90074 : Forces 14 118 13 [1,3,12,0,5,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161450 : Forces 14 118 15 [1,3,0,12,5,11,10,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step161451 : Forces 14 118 15 [1,3,14,12,5,11,10,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step186447 : Forces 14 118 19 [1,3,0,12,5,11,10,14,9,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186448 : Forces 14 118 19 [1,3,18,12,5,11,10,14,9,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step186449 : Forces 14 118 19 [1,3,0,12,5,11,10,14,9,18,7,6,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step185015 : Forces 14 118 18 [1,3,0,12,5,11,10,14,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step186447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180995 : Forces 14 118 17 [1,3,0,12,5,11,10,14,9,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step185015
  decide +kernel

theorem step174082 : Forces 14 118 16 [1,3,0,12,5,11,10,14,9,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step180995
  decide +kernel

theorem step161452 : Forces 14 118 15 [1,3,0,12,5,11,10,14,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174082
  decide +kernel

theorem step161453 : Forces 14 118 15 [1,3,0,12,5,11,10,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step134482 : Forces 14 118 14 [1,3,0,12,5,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161452⟩, True.intro⟩, step161453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90075 : Forces 14 118 13 [1,3,0,12,5,11,10,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134482
  decide +kernel

theorem step90076 : Forces 14 118 13 [1,3,0,0,5,11,10,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step90077 : Forces 14 118 13 [1,3,0,0,5,11,10,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step51241 : Forces 14 118 12 [1,3,0,0,5,11,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90074⟩, step90075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90076⟩, True.intro⟩, step90077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90078 : Forces 14 118 13 [1,3,0,0,5,0,10,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90079 : Forces 14 118 13 [1,3,12,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161454 : Forces 14 118 15 [1,3,0,12,5,0,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161455 : Forces 14 118 15 [1,3,14,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step180996 : Forces 14 118 17 [1,3,0,12,5,14,10,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180997 : Forces 14 118 17 [1,3,16,12,5,14,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180998 : Forces 14 118 17 [1,3,0,12,5,14,10,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174083 : Forces 14 118 16 [1,3,0,12,5,14,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161456 : Forces 14 118 15 [1,3,0,12,5,14,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174083
  decide +kernel

theorem step161457 : Forces 14 118 15 [1,3,0,12,5,0,10,11,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134483 : Forces 14 118 14 [1,3,0,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161455⟩, True.intro⟩, True.intro⟩, step161456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90080 : Forces 14 118 13 [1,3,0,12,5,0,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134483
  decide +kernel

theorem step161458 : Forces 14 118 15 [1,3,0,0,5,12,10,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161459 : Forces 14 118 15 [1,3,14,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step180999 : Forces 14 118 17 [1,3,0,14,5,12,10,11,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181000 : Forces 14 118 17 [1,3,16,14,5,12,10,11,9,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step181001 : Forces 14 118 17 [1,3,0,14,5,12,10,11,9,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174084 : Forces 14 118 16 [1,3,0,14,5,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step180999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161460 : Forces 14 118 15 [1,3,0,14,5,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174084
  decide +kernel

theorem step161461 : Forces 14 118 15 [1,3,0,0,5,12,10,11,9,14,7,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step134484 : Forces 14 118 14 [1,3,0,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161459⟩, step161460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90081 : Forces 14 118 13 [1,3,0,0,5,12,10,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134484
  decide +kernel

theorem step90082 : Forces 14 118 13 [1,3,0,0,5,0,10,11,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step51242 : Forces 14 118 12 [1,3,0,0,5,0,10,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90079⟩, step90080⟩, True.intro⟩, step90081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51243 : Forces 14 118 12 [1,3,0,0,5,0,10,0,9,11,7,6,2] [] Required := by
  refine priced 10000 [(351,p 0x5ca41c990628f2c518828c2),(175,p 0x5ca41c890628f2c518828c2),(176,p 0x54a41c890628f2c518828c2),(175,p 0x54a41c890628d2c518828c2),(702,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27679 : Forces 14 118 11 [1,3,0,0,5,0,10,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step51238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51239⟩, step51240⟩, True.intro⟩, step51241⟩, True.intro⟩, step51242⟩, True.intro⟩, step51243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51244 : Forces 14 118 12 [1,3,0,0,5,0,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step51245 : Forces 14 118 12 [1,3,11,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step90083 : Forces 14 118 13 [1,3,0,11,5,0,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step90084 : Forces 14 118 13 [1,3,12,11,5,0,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90085 : Forces 14 118 13 [1,3,0,11,5,12,0,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step161462 : Forces 14 118 15 [1,3,0,11,5,0,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161463 : Forces 14 118 15 [1,3,14,11,5,0,12,10,9,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa48b520528e4c83143188),(1,p 0x1529491a318a),(3,p 0x294a1a318a)] ?_
  decide +kernel

theorem step161464 : Forces 14 118 15 [1,3,0,11,5,14,12,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161465 : Forces 14 118 15 [1,3,0,11,5,0,12,10,9,14,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step134485 : Forces 14 118 14 [1,3,0,11,5,0,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161463⟩, True.intro⟩, True.intro⟩, step161464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90086 : Forces 14 118 13 [1,3,0,11,5,0,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134485
  decide +kernel

theorem step90087 : Forces 14 118 13 [1,3,0,11,5,0,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51246 : Forces 14 118 12 [1,3,0,11,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90084⟩, True.intro⟩, True.intro⟩, step90085⟩, step90086⟩, True.intro⟩, True.intro⟩, step90087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90088 : Forces 14 118 13 [1,3,0,0,5,11,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step90089 : Forces 14 118 13 [1,3,12,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step90090 : Forces 14 118 13 [1,3,0,12,5,11,0,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step161466 : Forces 14 118 15 [1,3,0,0,5,11,12,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161467 : Forces 14 118 15 [1,3,14,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step161468 : Forces 14 118 15 [1,3,0,14,5,11,12,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161469 : Forces 14 118 15 [1,3,0,0,5,11,12,10,9,14,7,6,2] [] Required := by
  refine collision 4 8 8 13 38 ?_
  decide +kernel

theorem step134486 : Forces 14 118 14 [1,3,0,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161467⟩, step161468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90091 : Forces 14 118 13 [1,3,0,0,5,11,12,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134486
  decide +kernel

theorem step90092 : Forces 14 118 13 [1,3,0,0,5,11,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51247 : Forces 14 118 12 [1,3,0,0,5,11,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90089⟩, step90090⟩, True.intro⟩, True.intro⟩, step90091⟩, True.intro⟩, True.intro⟩, step90092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90093 : Forces 14 118 13 [1,3,0,0,5,0,11,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step90094 : Forces 14 118 13 [1,3,12,0,5,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161470 : Forces 14 118 15 [1,3,0,12,5,0,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161471 : Forces 14 118 15 [1,3,14,12,5,0,11,10,9,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step161472 : Forces 14 118 15 [1,3,0,12,5,14,11,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161473 : Forces 14 118 15 [1,3,0,12,5,0,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134487 : Forces 14 118 14 [1,3,0,12,5,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161471⟩, True.intro⟩, True.intro⟩, step161472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90095 : Forces 14 118 13 [1,3,0,12,5,0,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134487
  decide +kernel

theorem step161474 : Forces 14 118 15 [1,3,0,0,5,12,11,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161475 : Forces 14 118 15 [1,3,14,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161476 : Forces 14 118 15 [1,3,0,14,5,12,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161477 : Forces 14 118 15 [1,3,0,0,5,12,11,10,9,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step134488 : Forces 14 118 14 [1,3,0,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step161474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161475⟩, step161476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90096 : Forces 14 118 13 [1,3,0,0,5,12,11,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step134488
  decide +kernel

theorem step90097 : Forces 14 118 13 [1,3,0,0,5,0,11,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step51248 : Forces 14 118 12 [1,3,0,0,5,0,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step90093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90094⟩, step90095⟩, True.intro⟩, step90096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51249 : Forces 14 118 12 [1,3,0,0,5,0,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27680 : Forces 14 118 11 [1,3,0,0,5,0,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step51244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51245⟩, step51246⟩, True.intro⟩, step51247⟩, step51248⟩, True.intro⟩, True.intro⟩, step51249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27681 : Forces 14 118 11 [1,3,0,0,5,0,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step14469 : Forces 14 118 10 [1,3,0,0,5,0,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step27675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27676⟩, step27677⟩, True.intro⟩, step27678⟩, step27679⟩, step27680⟩, True.intro⟩, step27681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14470 : Forces 14 118 10 [1,3,0,0,5,0,0,0,0,9,7,6,2] [] Required := by
  refine priced 10002 [(556,p 0x36baa890628f2c518828c2),(92,p 0x32aa6890628f2c518828c2),(93,p 0x2eaa288e628d2c518828c2),(463,p 0x2a9a278e628d1c318818c2),(648,p 0x2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step1470 : Forces 14 118 7 [1,3,0,0,0,5,0,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6baa49cc44f34518828c2),(2,p 0xdb6daaaa641cc3cd24418820c2),(2,p 0xdb6aa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1471 : Forces 14 118 7 [1,3,6,0,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(208,p 0x6db6db5d528e62678c41862083102),(313,p 0x6db6db5d524e62268c41862083102),(104,p 0x6db6d755120e61e58841842082102),(625,p 0x6db5d54d120e61a48841842082102),(104,p 0x1b6d75533c73986922106),(313,p 0x6d755344f1ce61a2108),(833,p 0x6d755344739c294a)] ?_
  decide +kernel

theorem step3075 : Forces 14 118 8 [1,3,0,6,0,5,0,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5d524e622394834518828c2),(2,p 0x6db6d555320e61e314824418820c2),(2,p 0x1b6d54d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3076 : Forces 14 118 8 [1,3,7,6,0,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(114,p 0x36db6db6a9473131ca40c51862883142),(113,p 0x36db6daea9473131ca40c51862883142),(228,p 0x36db6daea9273111ca40c51862883142),(454,p 0x6db6d755324e61e3148),(227,p 0x6db6d54d120e61e3148),(228,p 0x1b6d54d3447398314a),(1136,p 0x6318)] ?_
  decide +kernel

theorem step3077 : Forces 14 118 8 [1,3,0,6,7,5,0,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(181,p 0x36db6daea92730839441c834618830c2),(602,p 0x36db6daea92730839439c834518828c2),(181,p 0x36db6baa992730839439c834518828c2),(120,p 0xdb6aa68a239cc)] ?_
  decide +kernel

theorem step3078 : Forces 14 118 8 [1,3,0,6,0,5,7,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(59,p 0x36db6dae520e29062239483c618830c2),(119,p 0x36db6daa4a0e25062239483c618830c2),(59,p 0x36db6daa4a0e250622394834518828c2),(946,p 0x36db6baa4a0e25061e394824418820c2),(119,p 0x36db6aaa4a0e21061e314824418820c2),(118,p 0x36daeaa64a0e21061e314824418820c2)] ?_
  decide +kernel

end Pure14L118
