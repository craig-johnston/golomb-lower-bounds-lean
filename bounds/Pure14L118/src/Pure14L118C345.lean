import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30394 : Forces 14 118 11 [1,3,0,0,0,0,9,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step30395 : Forces 14 118 11 [1,3,10,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56187 : Forces 14 118 12 [1,3,0,10,0,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step56188 : Forces 14 118 12 [1,3,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96610 : Forces 14 118 13 [1,3,0,10,11,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96611 : Forces 14 118 13 [1,3,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96612 : Forces 14 118 13 [1,3,0,10,11,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step96613 : Forces 14 118 13 [1,3,0,10,11,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96614 : Forces 14 118 13 [1,3,0,10,11,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step56189 : Forces 14 118 12 [1,3,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96611⟩, True.intro⟩, True.intro⟩, step96612⟩, True.intro⟩, step96613⟩, True.intro⟩, step96614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96615 : Forces 14 118 13 [1,3,0,10,0,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96616 : Forces 14 118 13 [1,3,12,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164304 : Forces 14 118 15 [1,3,0,10,12,11,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181644 : Forces 14 118 17 [1,3,14,10,12,11,9,0,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181645 : Forces 14 118 17 [1,3,14,10,12,11,9,16,5,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step181646 : Forces 14 118 17 [1,3,14,10,12,11,9,0,5,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step175029 : Forces 14 118 16 [1,3,14,10,12,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181645⟩, True.intro⟩, step181646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164305 : Forces 14 118 15 [1,3,14,10,12,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175029
  decide +kernel

theorem step164306 : Forces 14 118 15 [1,3,0,10,12,11,9,14,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164307 : Forces 14 118 15 [1,3,0,10,12,11,9,0,5,14,7,6,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step138334 : Forces 14 118 14 [1,3,0,10,12,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164306⟩, True.intro⟩, step164307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96617 : Forces 14 118 13 [1,3,0,10,12,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138334
  decide +kernel

theorem step164308 : Forces 14 118 15 [1,3,0,10,0,11,9,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164309 : Forces 14 118 15 [1,3,14,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181647 : Forces 14 118 17 [1,3,0,10,14,11,9,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181648 : Forces 14 118 17 [1,3,16,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step181649 : Forces 14 118 17 [1,3,0,10,14,11,9,12,5,16,7,6,2] [] Required := by
  refine collision 4 7 8 12 34 ?_
  decide +kernel

theorem step175030 : Forces 14 118 16 [1,3,0,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164310 : Forces 14 118 15 [1,3,0,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175030
  decide +kernel

theorem step164311 : Forces 14 118 15 [1,3,0,10,0,11,9,12,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step138335 : Forces 14 118 14 [1,3,0,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164309⟩, True.intro⟩, step164310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96618 : Forces 14 118 13 [1,3,0,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138335
  decide +kernel

theorem step96619 : Forces 14 118 13 [1,3,0,10,0,11,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56190 : Forces 14 118 12 [1,3,0,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96616⟩, True.intro⟩, step96617⟩, True.intro⟩, True.intro⟩, step96618⟩, True.intro⟩, step96619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96620 : Forces 14 118 13 [1,3,0,10,0,0,9,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step96621 : Forces 14 118 13 [1,3,12,10,0,0,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164312 : Forces 14 118 15 [1,3,0,10,12,0,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164313 : Forces 14 118 15 [1,3,14,10,12,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1729491e318a),(2,p 0xa528318c)] ?_
  decide +kernel

theorem step185249 : Forces 14 118 18 [1,3,0,10,12,14,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185250 : Forces 14 118 18 [1,3,17,10,12,14,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185251 : Forces 14 118 18 [1,3,0,10,12,14,9,11,5,17,7,6,2] [] Required := by
  refine collision 4 7 8 12 35 ?_
  decide +kernel

theorem step181650 : Forces 14 118 17 [1,3,0,10,12,14,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175031 : Forces 14 118 16 [1,3,0,10,12,14,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181650
  decide +kernel

theorem step164314 : Forces 14 118 15 [1,3,0,10,12,14,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175031
  decide +kernel

theorem step164315 : Forces 14 118 15 [1,3,0,10,12,0,9,11,5,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step138336 : Forces 14 118 14 [1,3,0,10,12,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164313⟩, True.intro⟩, True.intro⟩, step164314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96622 : Forces 14 118 13 [1,3,0,10,12,0,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138336
  decide +kernel

theorem step164316 : Forces 14 118 15 [1,3,0,10,0,12,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164317 : Forces 14 118 15 [1,3,14,10,0,12,9,11,5,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step185252 : Forces 14 118 18 [1,3,0,10,14,12,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185253 : Forces 14 118 18 [1,3,17,10,14,12,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185254 : Forces 14 118 18 [1,3,0,10,14,12,9,11,5,17,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181651 : Forces 14 118 17 [1,3,0,10,14,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175032 : Forces 14 118 16 [1,3,0,10,14,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181651
  decide +kernel

theorem step164318 : Forces 14 118 15 [1,3,0,10,14,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175032
  decide +kernel

theorem step164319 : Forces 14 118 15 [1,3,0,10,0,12,9,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138337 : Forces 14 118 14 [1,3,0,10,0,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164317⟩, True.intro⟩, step164318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96623 : Forces 14 118 13 [1,3,0,10,0,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138337
  decide +kernel

theorem step96624 : Forces 14 118 13 [1,3,0,10,0,0,9,11,5,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step56191 : Forces 14 118 12 [1,3,0,10,0,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96621⟩, True.intro⟩, step96622⟩, step96623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56192 : Forces 14 118 12 [1,3,0,10,0,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30396 : Forces 14 118 11 [1,3,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56188⟩, True.intro⟩, step56189⟩, step56190⟩, True.intro⟩, step56191⟩, True.intro⟩, step56192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56193 : Forces 14 118 12 [1,3,0,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56194 : Forces 14 118 12 [1,3,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96625 : Forces 14 118 13 [1,3,0,11,10,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96626 : Forces 14 118 13 [1,3,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96627 : Forces 14 118 13 [1,3,0,11,10,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step96628 : Forces 14 118 13 [1,3,0,11,10,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96629 : Forces 14 118 13 [1,3,0,11,10,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step56195 : Forces 14 118 12 [1,3,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96626⟩, True.intro⟩, True.intro⟩, step96627⟩, True.intro⟩, step96628⟩, True.intro⟩, step96629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96630 : Forces 14 118 13 [1,3,0,0,10,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96631 : Forces 14 118 13 [1,3,12,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164320 : Forces 14 118 15 [1,3,0,12,10,11,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164321 : Forces 14 118 15 [1,3,14,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step181652 : Forces 14 118 17 [1,3,0,12,10,11,9,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181653 : Forces 14 118 17 [1,3,16,12,10,11,9,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181654 : Forces 14 118 17 [1,3,0,12,10,11,9,14,5,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step175033 : Forces 14 118 16 [1,3,0,12,10,11,9,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164322 : Forces 14 118 15 [1,3,0,12,10,11,9,14,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175033
  decide +kernel

theorem step164323 : Forces 14 118 15 [1,3,0,12,10,11,9,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138338 : Forces 14 118 14 [1,3,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164322⟩, True.intro⟩, step164323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96632 : Forces 14 118 13 [1,3,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138338
  decide +kernel

theorem step96633 : Forces 14 118 13 [1,3,0,0,10,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step96634 : Forces 14 118 13 [1,3,0,0,10,11,9,0,5,12,7,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step56196 : Forces 14 118 12 [1,3,0,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96631⟩, step96632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96633⟩, True.intro⟩, step96634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96635 : Forces 14 118 13 [1,3,0,0,10,0,9,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step96636 : Forces 14 118 13 [1,3,12,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164324 : Forces 14 118 15 [1,3,0,12,10,0,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164325 : Forces 14 118 15 [1,3,14,12,10,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x1729491e318a),(2,p 0xa528318c)] ?_
  decide +kernel

theorem step185255 : Forces 14 118 18 [1,3,0,12,10,14,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185256 : Forces 14 118 18 [1,3,17,12,10,14,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185257 : Forces 14 118 18 [1,3,0,12,10,14,9,11,5,17,7,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step181655 : Forces 14 118 17 [1,3,0,12,10,14,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175034 : Forces 14 118 16 [1,3,0,12,10,14,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181655
  decide +kernel

theorem step164326 : Forces 14 118 15 [1,3,0,12,10,14,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175034
  decide +kernel

theorem step164327 : Forces 14 118 15 [1,3,0,12,10,0,9,11,5,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step138339 : Forces 14 118 14 [1,3,0,12,10,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164325⟩, True.intro⟩, True.intro⟩, step164326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96637 : Forces 14 118 13 [1,3,0,12,10,0,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138339
  decide +kernel

theorem step164328 : Forces 14 118 15 [1,3,0,0,10,12,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164329 : Forces 14 118 15 [1,3,14,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185258 : Forces 14 118 18 [1,3,0,14,10,12,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185259 : Forces 14 118 18 [1,3,17,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185260 : Forces 14 118 18 [1,3,0,14,10,12,9,11,5,17,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step181656 : Forces 14 118 17 [1,3,0,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175035 : Forces 14 118 16 [1,3,0,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181656
  decide +kernel

theorem step164330 : Forces 14 118 15 [1,3,0,14,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175035
  decide +kernel

theorem step164331 : Forces 14 118 15 [1,3,0,0,10,12,9,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138340 : Forces 14 118 14 [1,3,0,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164329⟩, step164330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96638 : Forces 14 118 13 [1,3,0,0,10,12,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138340
  decide +kernel

theorem step96639 : Forces 14 118 13 [1,3,0,0,10,0,9,11,5,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step56197 : Forces 14 118 12 [1,3,0,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96636⟩, step96637⟩, True.intro⟩, step96638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56198 : Forces 14 118 12 [1,3,0,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30397 : Forces 14 118 11 [1,3,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56194⟩, step56195⟩, True.intro⟩, step56196⟩, True.intro⟩, step56197⟩, True.intro⟩, step56198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56199 : Forces 14 118 12 [1,3,0,0,0,10,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step56200 : Forces 14 118 12 [1,3,11,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96640 : Forces 14 118 13 [1,3,0,11,0,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96641 : Forces 14 118 13 [1,3,12,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164332 : Forces 14 118 15 [1,3,0,11,12,10,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181657 : Forces 14 118 17 [1,3,14,11,12,10,9,0,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181658 : Forces 14 118 17 [1,3,14,11,12,10,9,16,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step181659 : Forces 14 118 17 [1,3,14,11,12,10,9,0,5,16,7,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step175036 : Forces 14 118 16 [1,3,14,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181658⟩, True.intro⟩, step181659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164333 : Forces 14 118 15 [1,3,14,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175036
  decide +kernel

theorem step164334 : Forces 14 118 15 [1,3,0,11,12,10,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step164335 : Forces 14 118 15 [1,3,0,11,12,10,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step138341 : Forces 14 118 14 [1,3,0,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164334⟩, True.intro⟩, step164335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96642 : Forces 14 118 13 [1,3,0,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138341
  decide +kernel

theorem step164336 : Forces 14 118 15 [1,3,0,11,0,10,9,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164337 : Forces 14 118 15 [1,3,14,11,0,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181660 : Forces 14 118 17 [1,3,0,11,14,10,9,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181661 : Forces 14 118 17 [1,3,16,11,14,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step181662 : Forces 14 118 17 [1,3,0,11,14,10,9,12,5,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175037 : Forces 14 118 16 [1,3,0,11,14,10,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164338 : Forces 14 118 15 [1,3,0,11,14,10,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175037
  decide +kernel

theorem step164339 : Forces 14 118 15 [1,3,0,11,0,10,9,12,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step138342 : Forces 14 118 14 [1,3,0,11,0,10,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164337⟩, True.intro⟩, step164338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96643 : Forces 14 118 13 [1,3,0,11,0,10,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138342
  decide +kernel

theorem step96644 : Forces 14 118 13 [1,3,0,11,0,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step56201 : Forces 14 118 12 [1,3,0,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96641⟩, True.intro⟩, step96642⟩, True.intro⟩, True.intro⟩, step96643⟩, True.intro⟩, step96644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96645 : Forces 14 118 13 [1,3,0,0,11,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96646 : Forces 14 118 13 [1,3,12,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164340 : Forces 14 118 15 [1,3,0,12,11,10,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164341 : Forces 14 118 15 [1,3,14,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step164342 : Forces 14 118 15 [1,3,0,12,11,10,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step164343 : Forces 14 118 15 [1,3,0,12,11,10,9,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138343 : Forces 14 118 14 [1,3,0,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164342⟩, True.intro⟩, step164343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96647 : Forces 14 118 13 [1,3,0,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138343
  decide +kernel

theorem step96648 : Forces 14 118 13 [1,3,0,0,11,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step96649 : Forces 14 118 13 [1,3,0,0,11,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step56202 : Forces 14 118 12 [1,3,0,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96646⟩, step96647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96648⟩, True.intro⟩, step96649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96650 : Forces 14 118 13 [1,3,0,0,0,10,9,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step96651 : Forces 14 118 13 [1,3,12,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164344 : Forces 14 118 15 [1,3,0,12,0,10,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164345 : Forces 14 118 15 [1,3,14,12,0,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step185261 : Forces 14 118 18 [1,3,0,12,14,10,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185262 : Forces 14 118 18 [1,3,17,12,14,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185263 : Forces 14 118 18 [1,3,0,12,14,10,9,11,5,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181663 : Forces 14 118 17 [1,3,0,12,14,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175038 : Forces 14 118 16 [1,3,0,12,14,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181663
  decide +kernel

theorem step164346 : Forces 14 118 15 [1,3,0,12,14,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175038
  decide +kernel

theorem step164347 : Forces 14 118 15 [1,3,0,12,0,10,9,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step138344 : Forces 14 118 14 [1,3,0,12,0,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164345⟩, True.intro⟩, step164346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96652 : Forces 14 118 13 [1,3,0,12,0,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138344
  decide +kernel

theorem step164348 : Forces 14 118 15 [1,3,0,0,12,10,9,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step164349 : Forces 14 118 15 [1,3,14,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step185264 : Forces 14 118 18 [1,3,0,14,12,10,9,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185265 : Forces 14 118 18 [1,3,17,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step185266 : Forces 14 118 18 [1,3,0,14,12,10,9,11,5,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181664 : Forces 14 118 17 [1,3,0,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175039 : Forces 14 118 16 [1,3,0,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181664
  decide +kernel

theorem step164350 : Forces 14 118 15 [1,3,0,14,12,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175039
  decide +kernel

theorem step164351 : Forces 14 118 15 [1,3,0,0,12,10,9,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step138345 : Forces 14 118 14 [1,3,0,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164349⟩, step164350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96653 : Forces 14 118 13 [1,3,0,0,12,10,9,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138345
  decide +kernel

theorem step96654 : Forces 14 118 13 [1,3,0,0,0,10,9,11,5,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step56203 : Forces 14 118 12 [1,3,0,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96651⟩, step96652⟩, step96653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56204 : Forces 14 118 12 [1,3,0,0,0,10,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30398 : Forces 14 118 11 [1,3,0,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56200⟩, step56201⟩, step56202⟩, True.intro⟩, True.intro⟩, step56203⟩, True.intro⟩, step56204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30399 : Forces 14 118 11 [1,3,0,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30400 : Forces 14 118 11 [1,3,0,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16428 : Forces 14 118 10 [1,3,0,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step30394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30395⟩, step30396⟩, step30397⟩, step30398⟩, True.intro⟩, step30399⟩, True.intro⟩, step30400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30401 : Forces 14 118 11 [1,3,0,0,0,0,0,9,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step30402 : Forces 14 118 11 [1,3,10,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step30403 : Forces 14 118 11 [1,3,0,10,0,0,0,9,5,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x366a922d482699e31482c518828c2),(1,p 0x366a922d482699e31482c418820c2),(4,p 0xf34529418c6),(2,p 0x79a294a)] ?_
  decide +kernel

theorem step30404 : Forces 14 118 11 [1,3,0,0,10,0,0,9,5,0,7,6,2] [] Required := by
  refine priced 9998 [(769,p 0x366a9235482a990628d2c518828c2),(3077,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step56205 : Forces 14 118 12 [1,3,0,0,0,10,0,9,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step56206 : Forces 14 118 12 [1,3,11,0,0,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step56207 : Forces 14 118 12 [1,3,0,11,0,10,0,9,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b354916a41324e61e31482c418820c2),(3,p 0xe738529418c6)] ?_
  decide +kernel

theorem step96655 : Forces 14 118 13 [1,3,0,0,11,10,0,9,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step96656 : Forces 14 118 13 [1,3,12,0,11,10,0,9,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step181665 : Forces 14 118 17 [1,3,0,12,11,10,0,9,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step181666 : Forces 14 118 17 [1,3,16,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd52462904c939839ca)] ?_
  decide +kernel

theorem step185267 : Forces 14 118 18 [1,3,0,12,11,10,16,9,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185268 : Forces 14 118 18 [1,3,17,12,11,10,16,9,5,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step185269 : Forces 14 118 18 [1,3,0,12,11,10,16,9,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181667 : Forces 14 118 17 [1,3,0,12,11,10,16,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181668 : Forces 14 118 17 [1,3,0,12,11,10,0,9,5,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step175040 : Forces 14 118 16 [1,3,0,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181667⟩, True.intro⟩, True.intro⟩, step181668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164352 : Forces 14 118 15 [1,3,0,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175040
  decide +kernel

theorem step138346 : Forces 14 118 14 [1,3,0,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step164352
  decide +kernel

theorem step96657 : Forces 14 118 13 [1,3,0,12,11,10,0,9,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138346
  decide +kernel

theorem step96658 : Forces 14 118 13 [1,3,0,0,11,10,12,9,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step96659 : Forces 14 118 13 [1,3,0,0,11,10,0,9,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step56208 : Forces 14 118 12 [1,3,0,0,11,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96656⟩, step96657⟩, True.intro⟩, True.intro⟩, step96658⟩, True.intro⟩, True.intro⟩, step96659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56209 : Forces 14 118 12 [1,3,0,0,0,10,11,9,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5245a903cd24418820c2),(4,p 0x59218c6)] ?_
  decide +kernel

theorem step56210 : Forces 14 118 12 [1,3,0,0,0,10,0,9,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30405 : Forces 14 118 11 [1,3,0,0,0,10,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56206⟩, step56207⟩, step56208⟩, True.intro⟩, step56209⟩, True.intro⟩, True.intro⟩, step56210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30406 : Forces 14 118 11 [1,3,0,0,0,0,10,9,5,0,7,6,2] [] Required := by
  refine priced 10001 [(444,p 0x366a92354816a3934cf2c518828c2),(223,p 0x1b354916a4133cd24418820c2),(1555,p 0x14a50d2c91c318818c2),(2445,p 0x6962108)] ?_
  decide +kernel

theorem step30407 : Forces 14 118 11 [1,3,0,0,0,0,0,9,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16429 : Forces 14 118 10 [1,3,0,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step30401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30402⟩, step30403⟩, step30404⟩, step30405⟩, step30406⟩, True.intro⟩, True.intro⟩, step30407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16430 : Forces 14 118 10 [1,3,0,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step1510 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,5,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb66ad46d755344f34518828c2),(2,p 0xdb66ad45554d13cd24418820c2),(2,p 0x366ad64d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1511 : Forces 14 118 7 [1,3,6,0,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x6db356a36baaaa278c41862083102),(167,p 0x6db356a2eaaa89e68a41852082902),(167,p 0x6db356a2eaa689e68a41842082102),(166,p 0x6db356a2eaa689e58a41842082102),(334,p 0x6db356a2aaa689e58841842082102),(333,p 0x1b2d6b2689e6962108),(833,p 0x6cb5ac9a279a294a)] ?_
  decide +kernel

theorem step3354 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa9a2394834518828c2),(2,p 0x6db356a2aaa689e314824418820c2),(2,p 0x6cd5ac9a689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3355 : Forces 14 118 8 [1,3,7,6,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(30,p 0x36d9ab51b6d55531ca40e51862883142),(31,p 0x36d9ab51b5d55531ca40e51862883142),(427,p 0x36d9ab51b5554d118a40c51852882942),(183,p 0x36d9ab5195534d118a40c51852882942),(183,p 0xdb66ad45554d14452902946),(122,p 0xdb66ad45554d13c52902946),(365,p 0x1b6cb5a8aa689e314a),(244,p 0x6cd5acaa689e314a),(61,p 0xd6309a279a294a),(366,p 0x6318)] ?_
  decide +kernel

theorem step3356 : Forces 14 118 8 [1,3,0,6,7,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9ab51b5d54c8314398834518828c2),(167,p 0x36d9ab517551448314398834518828c2),(83,p 0x6d92d6a2279a318a)] ?_
  decide +kernel

theorem step3357 : Forces 14 118 8 [1,3,0,6,0,7,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x36d9ab51b5d528e622414834618830c2),(833,p 0x36d9ab51755320e61e314824418820c2)] ?_
  decide +kernel

theorem step3358 : Forces 14 118 8 [1,3,0,6,0,0,7,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(122,p 0x36d9ab51b5ca41c9a239482c518828c2),(122,p 0x36d9ab5195ca41c9a239482c518828c2),(122,p 0x36d9ab51954a41c9a239482c518828c2),(244,p 0x36d9ab51754a41c99e39482c418820c2),(122,p 0x36d9ab51754a41c89e39482c418820c2),(488,p 0x36d9ab51754941c89e39482c418820c2),(121,p 0x36d9ab51554941c89a294824418820c2)] ?_
  decide +kernel

theorem step3359 : Forces 14 118 8 [1,3,0,6,0,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b2d282a9a2414834518828c2),(1,p 0x36d9ab51529282689a314824418820c2)] ?_
  decide +kernel

theorem step3360 : Forces 14 118 8 [1,3,0,6,0,0,0,0,7,5,0,0,2] [] Required := by
  refine priced 40 [(1,p 0x36d9ab50d5a4baaaa2394834518828c2),(2,p 0x36d9ab50d5a4baa9a2394834518828c2),(1,p 0x36d9ab50d5a4baa99a31482c518828c2)] ?_
  decide +kernel

theorem step3361 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,5,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x366b16358a36baa9a2394834518828c2),(1,p 0x366b16358a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step7959 : Forces 14 118 9 [1,3,0,6,0,0,0,0,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step7960 : Forces 14 118 9 [1,3,8,6,0,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 10002 [(30,p 0xd9ab51b6d55531ca40e51862883142),(31,p 0xd9ab51b5d55531ca40e51862883142),(427,p 0xd9ab51b5554d118a40c51852882942),(183,p 0xd9ab5195534d118a40c51852882942),(183,p 0x366ad45554d14452902946),(122,p 0x366ad45554d13c52902946),(365,p 0x6cb5a8aa689e314a),(244,p 0xd5acaa689e314a),(61,p 0x9a279a294a)] ?_
  decide +kernel

theorem step7961 : Forces 14 118 9 [1,3,0,6,8,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ab51b5d54c8314398834518828c2),(170,p 0xd9ab5174d144731439882c518828c2),(339,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step7962 : Forces 14 118 9 [1,3,0,6,0,8,0,0,0,5,0,7,2] [] Required := by
  refine priced 9997 [(222,p 0xd9ab51b65528e622414834618830c2),(111,p 0xd9ab51b5d528e622414834618830c2),(111,p 0xd9ab51b5d524e622394834618830c2),(667,p 0xd9ab51755320e61e314824418820c2),(111,p 0xd9ab51555320e61e314824418820c2),(222,p 0x39ce)] ?_
  decide +kernel

theorem step7963 : Forces 14 118 9 [1,3,0,6,0,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step7964 : Forces 14 118 9 [1,3,0,6,0,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 10004 [(188,p 0xd9ab51b31282aaa2414834618830c2),(312,p 0xd9ab51b2d282a9a239482c518828c2),(63,p 0xd9ab51729282a89e39482c518828c2),(250,p 0xd9ab51729282689e31482c418820c2),(437,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step7965 : Forces 14 118 9 [1,3,0,6,0,0,0,0,8,5,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0xd9ab50d5a4baaa9e394834618830c2),(667,p 0xd9ab50d5a4baaa9e39482c518828c2)] ?_
  decide +kernel

theorem step7966 : Forces 14 118 9 [1,3,0,6,0,0,0,0,0,5,8,7,2] [] Required := by
  refine priced 10000 [(667,p 0x36baa89e39482c518828c2),(666,p 0x2aaa689e314824418820c2),(667,p 0x44739c294a)] ?_
  decide +kernel

theorem step3362 : Forces 14 118 8 [1,3,0,6,0,0,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step7959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7960⟩, True.intro⟩, step7961⟩, step7962⟩, step7963⟩, step7964⟩, step7965⟩, True.intro⟩, step7966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1512 : Forces 14 118 7 [1,3,0,6,0,0,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step3354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3355⟩, True.intro⟩, step3356⟩, step3357⟩, step3358⟩, step3359⟩, step3360⟩, True.intro⟩, step3361⟩, step3362⟩, True.intro⟩
  decide +kernel

theorem step3363 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa990628f34518828c2),(2,p 0x6db356a2aaa688e628d24418820c2),(2,p 0x1b356b269a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3364 : Forces 14 118 8 [1,3,7,0,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9ab51b5d54c831478c41852082902),(289,p 0x36d9ab51b5d544831468c41852082902),(673,p 0x36d9ab51755344831468a41852082902),(288,p 0x6cb5acaa289e318a),(289,p 0x6cb5acaa279a318a),(288,p 0x6cb5ac9a279a318a),(577,p 0x6cb5ac9a239ce)] ?_
  decide +kernel

theorem step3365 : Forces 14 118 8 [1,3,0,7,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9ab51b5d54c8314398834518828c2),(167,p 0x36d9ab517551448314398834518828c2),(83,p 0x6d92d6a2279a318a)] ?_
  decide +kernel

end Pure14L118
