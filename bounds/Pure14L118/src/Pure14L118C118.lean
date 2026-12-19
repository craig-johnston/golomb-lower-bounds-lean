import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25472 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47212 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47213 : Forces 14 118 12 [1,6,10,11,8,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step47214 : Forces 14 118 12 [1,6,10,0,8,11,4,9,0,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1b6d5292814938949878a41852082902),(666,p 0x36aaa4a502527162106),(1334,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step85688 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85689 : Forces 14 118 13 [1,6,10,12,8,0,4,9,11,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step85690 : Forces 14 118 13 [1,6,10,0,8,12,4,9,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step160435 : Forces 14 118 15 [1,6,10,0,8,0,4,9,11,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160436 : Forces 14 118 15 [1,6,10,14,8,0,4,9,11,12,0,2,3] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step160437 : Forces 14 118 15 [1,6,10,0,8,14,4,9,11,12,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x356b162106)] ?_
  decide +kernel

theorem step160438 : Forces 14 118 15 [1,6,10,0,8,0,4,9,11,12,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132379 : Forces 14 118 14 [1,6,10,0,8,0,4,9,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step160435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160436⟩, True.intro⟩, step160437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85691 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step132379
  decide +kernel

theorem step85692 : Forces 14 118 13 [1,6,10,0,8,0,4,9,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47215 : Forces 14 118 12 [1,6,10,0,8,0,4,9,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step85688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85689⟩, True.intro⟩, step85690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85691⟩, step85692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85693 : Forces 14 118 13 [1,6,10,0,8,0,4,9,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85694 : Forces 14 118 13 [1,6,10,12,8,0,4,9,0,11,0,2,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c83144188),(844,p 0x366ad454a4a0524e4483143188),(120,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step85695 : Forces 14 118 13 [1,6,10,0,8,12,4,9,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step160439 : Forces 14 118 15 [1,6,10,0,8,0,4,9,12,11,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160440 : Forces 14 118 15 [1,6,10,14,8,0,4,9,12,11,0,2,3] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step173577 : Forces 14 118 16 [1,6,10,0,8,14,4,9,12,11,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173578 : Forces 14 118 16 [1,6,10,15,8,14,4,9,12,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step173579 : Forces 14 118 16 [1,6,10,0,8,14,4,9,12,11,15,2,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160441 : Forces 14 118 15 [1,6,10,0,8,14,4,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step173577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160442 : Forces 14 118 15 [1,6,10,0,8,0,4,9,12,11,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132380 : Forces 14 118 14 [1,6,10,0,8,0,4,9,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step160439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160440⟩, True.intro⟩, step160441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85696 : Forces 14 118 13 [1,6,10,0,8,0,4,9,12,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step132380
  decide +kernel

theorem step85697 : Forces 14 118 13 [1,6,10,0,8,0,4,9,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47216 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85694⟩, True.intro⟩, step85695⟩, True.intro⟩, True.intro⟩, step85696⟩, True.intro⟩, step85697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47217 : Forces 14 118 12 [1,6,10,0,8,0,4,9,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25473 : Forces 14 118 11 [1,6,10,0,8,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47213⟩, True.intro⟩, step47214⟩, True.intro⟩, True.intro⟩, step47215⟩, step47216⟩, step47217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25474 : Forces 14 118 11 [1,6,0,10,8,0,4,9,0,0,0,2,3] [] Required := by
  refine priced 10003 [(1053,p 0x6db64a4a0524e4c831439882c518828c2),(526,p 0x36a92948631818c6)] ?_
  decide +kernel

theorem step25475 : Forces 14 118 11 [1,6,0,0,8,10,4,9,0,0,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step47218 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step85698 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85699 : Forces 14 118 13 [1,6,11,12,8,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step85700 : Forces 14 118 13 [1,6,11,0,8,12,4,9,10,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step160443 : Forces 14 118 15 [1,6,11,0,8,0,4,9,10,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160444 : Forces 14 118 15 [1,6,11,14,8,0,4,9,10,12,0,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step160445 : Forces 14 118 15 [1,6,11,0,8,14,4,9,10,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step160446 : Forces 14 118 15 [1,6,11,0,8,0,4,9,10,12,14,2,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step132381 : Forces 14 118 14 [1,6,11,0,8,0,4,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step160443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160444⟩, True.intro⟩, step160445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85701 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step132381
  decide +kernel

theorem step85702 : Forces 14 118 13 [1,6,11,0,8,0,4,9,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47219 : Forces 14 118 12 [1,6,11,0,8,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step85698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85699⟩, True.intro⟩, step85700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85701⟩, step85702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47220 : Forces 14 118 12 [1,6,0,11,8,0,4,9,10,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47221 : Forces 14 118 12 [1,6,0,0,8,11,4,9,10,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step47222 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47223 : Forces 14 118 12 [1,6,0,0,8,0,4,9,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25476 : Forces 14 118 11 [1,6,0,0,8,0,4,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47219⟩, step47220⟩, True.intro⟩, step47221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47222⟩, step47223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47224 : Forces 14 118 12 [1,6,0,0,8,0,4,9,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step85703 : Forces 14 118 13 [1,6,11,0,8,0,4,9,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85704 : Forces 14 118 13 [1,6,11,12,8,0,4,9,0,10,0,2,3] [] Required := by
  refine priced 9998 [(361,p 0x366ad46cc4a0524e4c83144188),(844,p 0x366ad454a4a0524e4483143188),(120,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step85705 : Forces 14 118 13 [1,6,11,0,8,12,4,9,0,10,0,2,3] [] Required := by
  refine priced 10001 [(1176,p 0x6cd5a8a94940a49c68a41842082102),(589,p 0x1b316a2a4a502527162106),(588,p 0x4a52)] ?_
  decide +kernel

theorem step160447 : Forces 14 118 15 [1,6,11,0,8,0,4,9,12,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160448 : Forces 14 118 15 [1,6,11,14,8,0,4,9,12,10,0,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step160449 : Forces 14 118 15 [1,6,11,0,8,14,4,9,12,10,0,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step160450 : Forces 14 118 15 [1,6,11,0,8,0,4,9,12,10,14,2,3] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step132382 : Forces 14 118 14 [1,6,11,0,8,0,4,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step160447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160448⟩, True.intro⟩, step160449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85706 : Forces 14 118 13 [1,6,11,0,8,0,4,9,12,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step132382
  decide +kernel

theorem step85707 : Forces 14 118 13 [1,6,11,0,8,0,4,9,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47225 : Forces 14 118 12 [1,6,11,0,8,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85704⟩, True.intro⟩, step85705⟩, True.intro⟩, True.intro⟩, step85706⟩, True.intro⟩, step85707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47226 : Forces 14 118 12 [1,6,0,11,8,0,4,9,0,10,0,2,3] [] Required := by
  refine priced 10001 [(299,p 0x366ad46ca4a0524e4c831441882c518828c2),(447,p 0x366ad46ca4a0524e44831439882c518828c2),(299,p 0x366ad464a4a0524e44831439882c518828c2),(149,p 0x366ad45494a04a4e448314318824318818c2)] ?_
  decide +kernel

theorem step47227 : Forces 14 118 12 [1,6,0,0,8,11,4,9,0,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47228 : Forces 14 118 12 [1,6,0,0,8,0,4,9,11,10,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47229 : Forces 14 118 12 [1,6,0,0,8,0,4,9,0,10,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25477 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47225⟩, step47226⟩, True.intro⟩, step47227⟩, True.intro⟩, True.intro⟩, step47228⟩, True.intro⟩, step47229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25478 : Forces 14 118 11 [1,6,0,0,8,0,4,9,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step13385 : Forces 14 118 10 [1,6,0,0,8,0,4,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25473⟩, step25474⟩, True.intro⟩, step25475⟩, True.intro⟩, True.intro⟩, step25476⟩, step25477⟩, step25478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25479 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47230 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step47231 : Forces 14 118 12 [1,6,10,11,8,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step85708 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step85709 : Forces 14 118 13 [1,6,10,12,8,11,4,0,9,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step85710 : Forces 14 118 13 [1,6,10,0,8,11,4,12,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85711 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,12,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1b356a1ab495290712830841478a41852082902),(477,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step85712 : Forces 14 118 13 [1,6,10,0,8,11,4,0,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47232 : Forces 14 118 12 [1,6,10,0,8,11,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85710⟩, True.intro⟩, step85711⟩, step85712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85713 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85714 : Forces 14 118 13 [1,6,10,12,8,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step85715 : Forces 14 118 13 [1,6,10,0,8,12,4,11,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step132383 : Forces 14 118 14 [1,6,10,0,8,0,4,11,9,12,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132384 : Forces 14 118 14 [1,6,10,13,8,0,4,11,9,12,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step132385 : Forces 14 118 14 [1,6,10,0,8,13,4,11,9,12,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132386 : Forces 14 118 14 [1,6,10,0,8,0,4,11,9,12,13,2,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step85716 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step132383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132384⟩, True.intro⟩, step132385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85717 : Forces 14 118 13 [1,6,10,0,8,0,4,11,9,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47233 : Forces 14 118 12 [1,6,10,0,8,0,4,11,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85714⟩, True.intro⟩, step85715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85716⟩, step85717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85718 : Forces 14 118 13 [1,6,10,0,8,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85719 : Forces 14 118 13 [1,6,10,12,8,0,4,0,9,11,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step85720 : Forces 14 118 13 [1,6,10,0,8,12,4,0,9,11,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85721 : Forces 14 118 13 [1,6,10,0,8,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85722 : Forces 14 118 13 [1,6,10,0,8,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47234 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step85718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85719⟩, True.intro⟩, step85720⟩, True.intro⟩, step85721⟩, True.intro⟩, True.intro⟩, step85722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47235 : Forces 14 118 12 [1,6,10,0,8,0,4,0,9,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25480 : Forces 14 118 11 [1,6,10,0,8,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47231⟩, True.intro⟩, step47232⟩, True.intro⟩, step47233⟩, True.intro⟩, step47234⟩, step47235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25481 : Forces 14 118 11 [1,6,0,10,8,0,4,0,9,0,0,2,3] [] Required := by
  refine priced 10000 [(847,p 0x6db35492a520e4c831439882c518828c2),(170,p 0x6db31492a4a0e4c831439882c518828c2),(169,p 0xd94a51325071e318a24318818c2),(170,p 0xd5ac890838731818c6)] ?_
  decide +kernel

theorem step25482 : Forces 14 118 11 [1,6,0,0,8,10,4,0,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db35492a520e250610828f2c518828c2),(834,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step47236 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step85723 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step85724 : Forces 14 118 13 [1,6,11,12,8,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step85725 : Forces 14 118 13 [1,6,11,0,8,12,4,10,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c78c41852082902),(834,p 0x6ca5282108),(833,p 0x5294)] ?_
  decide +kernel

theorem step85726 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step85727 : Forces 14 118 13 [1,6,11,0,8,0,4,10,9,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47237 : Forces 14 118 12 [1,6,11,0,8,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step85723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85724⟩, True.intro⟩, step85725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85726⟩, step85727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47238 : Forces 14 118 12 [1,6,0,11,8,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step47239 : Forces 14 118 12 [1,6,0,0,8,11,4,10,9,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step47240 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step85728 : Forces 14 118 13 [1,6,0,0,8,0,4,10,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step85729 : Forces 14 118 13 [1,6,12,0,8,0,4,10,9,0,11,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step85730 : Forces 14 118 13 [1,6,0,12,8,0,4,10,9,0,11,2,3] [] Required := by
  refine priced 9999 [(952,p 0xd9aa48a520528e4c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step85731 : Forces 14 118 13 [1,6,0,0,8,12,4,10,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85732 : Forces 14 118 13 [1,6,0,0,8,0,4,10,9,12,11,2,3] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step47241 : Forces 14 118 12 [1,6,0,0,8,0,4,10,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85729⟩, step85730⟩, True.intro⟩, step85731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25483 : Forces 14 118 11 [1,6,0,0,8,0,4,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step47236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47237⟩, step47238⟩, True.intro⟩, step47239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47240⟩, step47241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25484 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,10,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628f2c518828c2),(477,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47242 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step132387 : Forces 14 118 14 [1,6,11,0,8,0,4,0,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step132388 : Forces 14 118 14 [1,6,11,13,8,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 11 [(2,p 0xd94a49325071e398a),(1,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step132389 : Forces 14 118 14 [1,6,11,0,8,13,4,0,9,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step132390 : Forces 14 118 14 [1,6,11,0,8,0,4,13,9,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step132391 : Forces 14 118 14 [1,6,11,0,8,0,4,0,9,13,10,2,3] [] Required := by
  refine priced 10001 [(714,p 0x2a520e4c831478a41852082902),(357,p 0x264a0e44731458841842082102),(358,p 0x99283911cc5162106)] ?_
  decide +kernel

theorem step85733 : Forces 14 118 13 [1,6,11,0,8,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step132387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132388⟩, True.intro⟩, step132389⟩, True.intro⟩, step132390⟩, True.intro⟩, step132391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47243 : Forces 14 118 12 [1,6,11,0,8,0,4,0,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85733
  decide +kernel

theorem step47244 : Forces 14 118 12 [1,6,0,11,8,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 9999 [(952,p 0x1b35492a520e4c831439882c518828c2),(477,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step47245 : Forces 14 118 12 [1,6,0,0,8,11,4,0,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step47246 : Forces 14 118 12 [1,6,0,0,8,0,4,11,9,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47247 : Forces 14 118 12 [1,6,0,0,8,0,4,0,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25485 : Forces 14 118 11 [1,6,0,0,8,0,4,0,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step47242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47243⟩, step47244⟩, True.intro⟩, step47245⟩, True.intro⟩, step47246⟩, True.intro⟩, step47247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13386 : Forces 14 118 10 [1,6,0,0,8,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25480⟩, step25481⟩, True.intro⟩, step25482⟩, True.intro⟩, step25483⟩, True.intro⟩, step25484⟩, step25485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25486 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47248 : Forces 14 118 12 [1,6,10,0,8,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step47249 : Forces 14 118 12 [1,6,10,11,8,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step85734 : Forces 14 118 13 [1,6,10,0,8,11,4,0,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step85735 : Forces 14 118 13 [1,6,10,12,8,11,4,0,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step85736 : Forces 14 118 13 [1,6,10,0,8,11,4,12,0,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step132392 : Forces 14 118 14 [1,6,10,0,8,11,4,0,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132393 : Forces 14 118 14 [1,6,10,13,8,11,4,0,12,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step132394 : Forces 14 118 14 [1,6,10,0,8,11,4,13,12,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step132395 : Forces 14 118 14 [1,6,10,0,8,11,4,0,12,9,13,2,3] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step85737 : Forces 14 118 13 [1,6,10,0,8,11,4,0,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step132392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132394⟩, True.intro⟩, True.intro⟩, step132395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85738 : Forces 14 118 13 [1,6,10,0,8,11,4,0,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47250 : Forces 14 118 12 [1,6,10,0,8,11,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85736⟩, step85737⟩, True.intro⟩, step85738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85739 : Forces 14 118 13 [1,6,10,0,8,0,4,11,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85740 : Forces 14 118 13 [1,6,10,12,8,0,4,11,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step85741 : Forces 14 118 13 [1,6,10,0,8,12,4,11,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step132396 : Forces 14 118 14 [1,6,10,0,8,0,4,11,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132397 : Forces 14 118 14 [1,6,10,13,8,0,4,11,12,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step132398 : Forces 14 118 14 [1,6,10,0,8,13,4,11,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132399 : Forces 14 118 14 [1,6,10,0,8,0,4,11,12,9,13,2,3] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step85742 : Forces 14 118 13 [1,6,10,0,8,0,4,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step132396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132397⟩, True.intro⟩, step132398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85743 : Forces 14 118 13 [1,6,10,0,8,0,4,11,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47251 : Forces 14 118 12 [1,6,10,0,8,0,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85740⟩, True.intro⟩, step85741⟩, True.intro⟩, True.intro⟩, step85742⟩, True.intro⟩, step85743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85744 : Forces 14 118 13 [1,6,10,0,8,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step85745 : Forces 14 118 13 [1,6,10,12,8,0,4,0,11,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step85746 : Forces 14 118 13 [1,6,10,0,8,12,4,0,11,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step85747 : Forces 14 118 13 [1,6,10,0,8,0,4,12,11,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step85748 : Forces 14 118 13 [1,6,10,0,8,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47252 : Forces 14 118 12 [1,6,10,0,8,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step85744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85745⟩, True.intro⟩, step85746⟩, True.intro⟩, step85747⟩, True.intro⟩, True.intro⟩, step85748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47253 : Forces 14 118 12 [1,6,10,0,8,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25487 : Forces 14 118 11 [1,6,10,0,8,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47249⟩, True.intro⟩, step47250⟩, True.intro⟩, step47251⟩, step47252⟩, True.intro⟩, step47253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25488 : Forces 14 118 11 [1,6,0,10,8,0,4,0,0,9,0,2,3] [] Required := by
  refine priced 9999 [(35,p 0x6cd5a8db66a0e54a314498844718838c2),(249,p 0x6cd5a8daa520e4c8314418834518828c2),(709,p 0x6cd5a8daa520e44831439882c518828c2),(142,p 0x6cd5a8aa6420e447314318824318818c2)] ?_
  decide +kernel

theorem step47254 : Forces 14 118 12 [1,6,0,0,8,10,4,0,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step47255 : Forces 14 118 12 [1,6,11,0,8,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step47256 : Forces 14 118 12 [1,6,0,11,8,10,4,0,0,9,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x366ad46d52907128308414420834518828c2),(111,p 0x1b356a36a948389418420a2c418820c2),(333,p 0x1b356a329928388418420a2c418820c2),(56,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step47257 : Forces 14 118 12 [1,6,0,0,8,10,4,11,0,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47258 : Forces 14 118 12 [1,6,0,0,8,10,4,0,11,9,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step47259 : Forces 14 118 12 [1,6,0,0,8,10,4,0,0,9,11,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step25489 : Forces 14 118 11 [1,6,0,0,8,10,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47255⟩, step47256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47257⟩, step47258⟩, True.intro⟩, step47259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47260 : Forces 14 118 12 [1,6,0,0,8,0,4,10,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step85749 : Forces 14 118 13 [1,6,11,0,8,0,4,10,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step85750 : Forces 14 118 13 [1,6,11,12,8,0,4,10,0,9,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step132400 : Forces 14 118 14 [1,6,11,0,8,12,4,10,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132401 : Forces 14 118 14 [1,6,11,13,8,12,4,10,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step173580 : Forces 14 118 16 [1,6,11,0,8,12,4,10,13,9,0,2,3] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step173581 : Forces 14 118 16 [1,6,11,15,8,12,4,10,13,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step173582 : Forces 14 118 16 [1,6,11,0,8,12,4,10,13,9,15,2,3] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step160451 : Forces 14 118 15 [1,6,11,0,8,12,4,10,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step173580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132402 : Forces 14 118 14 [1,6,11,0,8,12,4,10,13,9,0,2,3] [] Required := by
  refine advance 6 8 ?_ step160451
  decide +kernel

theorem step132403 : Forces 14 118 14 [1,6,11,0,8,12,4,10,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85751 : Forces 14 118 13 [1,6,11,0,8,12,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132402⟩, True.intro⟩, step132403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132404 : Forces 14 118 14 [1,6,11,0,8,0,4,10,12,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step132405 : Forces 14 118 14 [1,6,11,13,8,0,4,10,12,9,0,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step132406 : Forces 14 118 14 [1,6,11,0,8,13,4,10,12,9,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132407 : Forces 14 118 14 [1,6,11,0,8,0,4,10,12,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85752 : Forces 14 118 13 [1,6,11,0,8,0,4,10,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step132404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132405⟩, True.intro⟩, step132406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85753 : Forces 14 118 13 [1,6,11,0,8,0,4,10,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47261 : Forces 14 118 12 [1,6,11,0,8,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85750⟩, True.intro⟩, step85751⟩, True.intro⟩, True.intro⟩, step85752⟩, True.intro⟩, step85753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47262 : Forces 14 118 12 [1,6,0,11,8,0,4,10,0,9,0,2,3] [] Required := by
  refine priced 10001 [(299,p 0x366ad46ca4a0524e4c831441882c518828c2),(447,p 0x366ad46ca4a0524e44831439882c518828c2),(299,p 0x366ad464a4a0524e44831439882c518828c2),(149,p 0x366ad45494a04a4e448314318824318818c2)] ?_
  decide +kernel

theorem step47263 : Forces 14 118 12 [1,6,0,0,8,11,4,10,0,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0xd98b515252812938b24318818c2)] ?_
  decide +kernel

theorem step47264 : Forces 14 118 12 [1,6,0,0,8,0,4,10,11,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48c5a0992628f2c518828c2),(1,p 0xd9ab50d5a4992628f2c518828c2)] ?_
  decide +kernel

theorem step47265 : Forces 14 118 12 [1,6,0,0,8,0,4,10,0,9,11,2,3] [] Required := by
  refine priced 10001 [(556,p 0xd96940a49c890628f2c518828c2),(277,p 0xc94940949c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step25490 : Forces 14 118 11 [1,6,0,0,8,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step47260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47261⟩, step47262⟩, True.intro⟩, step47263⟩, True.intro⟩, True.intro⟩, step47264⟩, True.intro⟩, step47265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25491 : Forces 14 118 11 [1,6,0,0,8,0,4,0,10,9,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad254a41c990628f2c518828c2),(555,p 0x6cd5a86ad254a41c990628f2c418820c2)] ?_
  decide +kernel

theorem step25492 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,9,10,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13387 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25487⟩, step25488⟩, True.intro⟩, step25489⟩, True.intro⟩, step25490⟩, step25491⟩, True.intro⟩, step25492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25493 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25494 : Forces 14 118 11 [1,6,10,0,8,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 20 [(1,p 0x36caa4a0e44731458a41842082102),(1,p 0xdaa992838f1cc5162106),(2,p 0xba6890838f18c5162106),(1,p 0xaa6890838f18c5162106),(2,p 0xaa689083863182108)] ?_
  decide +kernel

theorem step25495 : Forces 14 118 11 [1,6,0,10,8,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10003 [(526,p 0x36daa520e4c831439882c518828c2),(527,p 0x36caa4a0e44831439882c518828c2),(526,p 0xaa6890838731818c6),(526,p 0x264210)] ?_
  decide +kernel

theorem step25496 : Forces 14 118 11 [1,6,0,0,8,10,4,0,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25497 : Forces 14 118 11 [1,6,0,0,8,0,4,10,0,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step85754 : Forces 14 118 13 [1,6,0,0,8,0,4,0,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step85755 : Forces 14 118 13 [1,6,12,0,8,0,4,0,10,0,9,2,3] [] Required := by
  refine priced 10001 [(1111,p 0x1b2949264a0e3c731458a41842082102),(556,p 0x6ca524992838f1cc5162106),(1666,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step132408 : Forces 14 118 14 [1,6,0,12,8,0,4,0,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132409 : Forces 14 118 14 [1,6,13,12,8,0,4,0,10,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132410 : Forces 14 118 14 [1,6,0,12,8,13,4,0,10,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step173583 : Forces 14 118 16 [1,6,0,12,8,0,4,13,10,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173584 : Forces 14 118 16 [1,6,15,12,8,0,4,13,10,0,9,2,3] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step173585 : Forces 14 118 16 [1,6,0,12,8,15,4,13,10,0,9,2,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step173586 : Forces 14 118 16 [1,6,0,12,8,0,4,13,10,15,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step160452 : Forces 14 118 15 [1,6,0,12,8,0,4,13,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step173583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173584⟩, True.intro⟩, True.intro⟩, step173585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132411 : Forces 14 118 14 [1,6,0,12,8,0,4,13,10,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160452
  decide +kernel

theorem step132412 : Forces 14 118 14 [1,6,0,12,8,0,4,0,10,13,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x2e520e4c831439882c518828c2),(422,p 0x2a520e4c831439882c518828c2),(94,p 0x264a0e447314318824418820c2),(235,p 0x13250722398a24418820c2),(141,p 0x13210722398a1c318818c2),(47,p 0x1321071e318a1c318818c2),(93,p 0x8420398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step85756 : Forces 14 118 13 [1,6,0,12,8,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step132408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132409⟩, True.intro⟩, True.intro⟩, step132410⟩, True.intro⟩, step132411⟩, True.intro⟩, step132412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85757 : Forces 14 118 13 [1,6,0,0,8,12,4,0,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step85758 : Forces 14 118 13 [1,6,0,0,8,0,4,12,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step85759 : Forces 14 118 13 [1,6,0,0,8,0,4,0,10,12,9,2,3] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step47266 : Forces 14 118 12 [1,6,0,0,8,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step85754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85755⟩, step85756⟩, True.intro⟩, step85757⟩, True.intro⟩, step85758⟩, True.intro⟩, step85759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25498 : Forces 14 118 11 [1,6,0,0,8,0,4,0,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47266
  decide +kernel

theorem step25499 : Forces 14 118 11 [1,6,0,0,8,0,4,0,0,10,9,2,3] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(132,p 0x154c841c78e628b2c418820c2),(658,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step13388 : Forces 14 118 10 [1,6,0,0,8,0,4,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25494⟩, step25495⟩, True.intro⟩, step25496⟩, True.intro⟩, step25497⟩, step25498⟩, step25499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
