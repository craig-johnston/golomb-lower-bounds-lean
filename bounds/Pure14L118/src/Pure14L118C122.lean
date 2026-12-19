import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25598 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step25599 : Forces 14 118 11 [1,6,10,0,0,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 10000 [(526,p 0x36629254941c89e58a41842082102),(702,p 0x3252924c941c79658841842082102),(351,p 0x14a51325071e5922106),(2632,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step85836 : Forces 14 118 13 [1,6,0,10,0,0,4,0,8,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step85837 : Forces 14 118 13 [1,6,12,10,0,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x6cc52499283913c52902946),(2857,p 0x21081a294a)] ?_
  decide +kernel

theorem step132479 : Forces 14 118 14 [1,6,0,10,12,0,4,0,8,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step132480 : Forces 14 118 14 [1,6,13,10,12,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xd96a493250722398a),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step173599 : Forces 14 118 16 [1,6,0,10,12,13,4,0,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173600 : Forces 14 118 16 [1,6,15,10,12,13,4,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step180648 : Forces 14 118 17 [1,6,0,10,12,13,4,15,8,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180649 : Forces 14 118 17 [1,6,16,10,12,13,4,15,8,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step180650 : Forces 14 118 17 [1,6,0,10,12,13,4,15,8,16,9,2,3] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step173601 : Forces 14 118 16 [1,6,0,10,12,13,4,15,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step180648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173602 : Forces 14 118 16 [1,6,0,10,12,13,4,0,8,15,9,2,3] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step160506 : Forces 14 118 15 [1,6,0,10,12,13,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173601⟩, True.intro⟩, step173602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132481 : Forces 14 118 14 [1,6,0,10,12,13,4,0,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160506
  decide +kernel

theorem step173603 : Forces 14 118 16 [1,6,0,10,12,0,4,13,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173604 : Forces 14 118 16 [1,6,15,10,12,0,4,13,8,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step180651 : Forces 14 118 17 [1,6,0,10,12,15,4,13,8,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180652 : Forces 14 118 17 [1,6,16,10,12,15,4,13,8,0,9,2,3] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step180653 : Forces 14 118 17 [1,6,0,10,12,15,4,13,8,16,9,2,3] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step173605 : Forces 14 118 16 [1,6,0,10,12,15,4,13,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step180651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173606 : Forces 14 118 16 [1,6,0,10,12,0,4,13,8,15,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step160507 : Forces 14 118 15 [1,6,0,10,12,0,4,13,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173604⟩, True.intro⟩, True.intro⟩, step173605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132482 : Forces 14 118 14 [1,6,0,10,12,0,4,13,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160507
  decide +kernel

theorem step132483 : Forces 14 118 14 [1,6,0,10,12,0,4,0,8,13,9,2,3] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step85838 : Forces 14 118 13 [1,6,0,10,12,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step132479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132480⟩, True.intro⟩, True.intro⟩, step132481⟩, True.intro⟩, step132482⟩, True.intro⟩, step132483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85839 : Forces 14 118 13 [1,6,0,10,0,12,4,0,8,0,9,2,3] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a4a0e25062239482c418820c2),(666,p 0x1b2d49264a0e21061e314824418820c2),(1334,p 0x10840529418c6)] ?_
  decide +kernel

theorem step85840 : Forces 14 118 13 [1,6,0,10,0,0,4,12,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step85841 : Forces 14 118 13 [1,6,0,10,0,0,4,0,8,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step47447 : Forces 14 118 12 [1,6,0,10,0,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step85836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85837⟩, True.intro⟩, step85838⟩, step85839⟩, True.intro⟩, step85840⟩, True.intro⟩, step85841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25600 : Forces 14 118 11 [1,6,0,10,0,0,4,0,8,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47447
  decide +kernel

theorem step85842 : Forces 14 118 13 [1,6,0,0,10,0,4,0,8,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step85843 : Forces 14 118 13 [1,6,12,0,10,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b3149264a0e44731458a41842082102),(2,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step132484 : Forces 14 118 14 [1,6,0,12,10,0,4,0,8,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173607 : Forces 14 118 16 [1,6,13,12,10,0,4,0,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step173608 : Forces 14 118 16 [1,6,13,12,10,15,4,0,8,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step173609 : Forces 14 118 16 [1,6,13,12,10,0,4,15,8,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step173610 : Forces 14 118 16 [1,6,13,12,10,0,4,0,8,15,9,2,3] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step160508 : Forces 14 118 15 [1,6,13,12,10,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173608⟩, True.intro⟩, step173609⟩, True.intro⟩, step173610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132485 : Forces 14 118 14 [1,6,13,12,10,0,4,0,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160508
  decide +kernel

theorem step173611 : Forces 14 118 16 [1,6,0,12,10,13,4,0,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step173612 : Forces 14 118 16 [1,6,15,12,10,13,4,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step173613 : Forces 14 118 16 [1,6,0,12,10,13,4,15,8,0,9,2,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step173614 : Forces 14 118 16 [1,6,0,12,10,13,4,0,8,15,9,2,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step160509 : Forces 14 118 15 [1,6,0,12,10,13,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173613⟩, True.intro⟩, step173614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132486 : Forces 14 118 14 [1,6,0,12,10,13,4,0,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160509
  decide +kernel

theorem step173615 : Forces 14 118 16 [1,6,0,12,10,0,4,13,8,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step173616 : Forces 14 118 16 [1,6,15,12,10,0,4,13,8,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step173617 : Forces 14 118 16 [1,6,0,12,10,15,4,13,8,0,9,2,3] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step173618 : Forces 14 118 16 [1,6,0,12,10,0,4,13,8,15,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step160510 : Forces 14 118 15 [1,6,0,12,10,0,4,13,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step173615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173616⟩, True.intro⟩, True.intro⟩, step173617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132487 : Forces 14 118 14 [1,6,0,12,10,0,4,13,8,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160510
  decide +kernel

theorem step132488 : Forces 14 118 14 [1,6,0,12,10,0,4,0,8,13,9,2,3] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step85844 : Forces 14 118 13 [1,6,0,12,10,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step132484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132485⟩, True.intro⟩, True.intro⟩, step132486⟩, True.intro⟩, step132487⟩, True.intro⟩, step132488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85845 : Forces 14 118 13 [1,6,0,0,10,12,4,0,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step85846 : Forces 14 118 13 [1,6,0,0,10,0,4,12,8,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step85847 : Forces 14 118 13 [1,6,0,0,10,0,4,0,8,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step47448 : Forces 14 118 12 [1,6,0,0,10,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step85842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85843⟩, step85844⟩, True.intro⟩, step85845⟩, True.intro⟩, step85846⟩, True.intro⟩, step85847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25601 : Forces 14 118 11 [1,6,0,0,10,0,4,0,8,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step47448
  decide +kernel

theorem step25602 : Forces 14 118 11 [1,6,0,0,0,10,4,0,8,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step25603 : Forces 14 118 11 [1,6,0,0,0,0,4,10,8,0,9,2,3] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step25604 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,10,9,2,3] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step13412 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step25598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25599⟩, step25600⟩, step25601⟩, step25602⟩, True.intro⟩, step25603⟩, True.intro⟩, step25604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
