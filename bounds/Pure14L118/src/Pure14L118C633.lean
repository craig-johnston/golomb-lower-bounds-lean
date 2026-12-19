import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35084 : Forces 14 118 11 [1,4,0,0,0,0,3,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step35085 : Forces 14 118 11 [1,4,10,0,0,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step66844 : Forces 14 118 12 [1,4,0,10,0,0,3,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66845 : Forces 14 118 12 [1,4,11,10,0,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113460 : Forces 14 118 13 [1,4,0,10,11,0,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113461 : Forces 14 118 13 [1,4,12,10,11,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113462 : Forces 14 118 13 [1,4,0,10,11,12,3,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113463 : Forces 14 118 13 [1,4,0,10,11,0,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113464 : Forces 14 118 13 [1,4,0,10,11,0,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step66846 : Forces 14 118 12 [1,4,0,10,11,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113461⟩, True.intro⟩, True.intro⟩, step113462⟩, True.intro⟩, step113463⟩, True.intro⟩, step113464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113465 : Forces 14 118 13 [1,4,0,10,0,11,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113466 : Forces 14 118 13 [1,4,12,10,0,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150650 : Forces 14 118 14 [1,4,0,10,12,11,3,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150651 : Forces 14 118 14 [1,4,13,10,12,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150652 : Forces 14 118 14 [1,4,0,10,12,11,3,13,7,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step150653 : Forces 14 118 14 [1,4,0,10,12,11,3,0,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step113467 : Forces 14 118 13 [1,4,0,10,12,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step150650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150652⟩, True.intro⟩, step150653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113468 : Forces 14 118 13 [1,4,0,10,0,11,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113469 : Forces 14 118 13 [1,4,0,10,0,11,3,0,7,12,9,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x2a4a0e25061e394824418820c2),(333,p 0x264a0e21061e394824418820c2),(667,p 0x44841c394a1c318818c2)] ?_
  decide +kernel

theorem step66847 : Forces 14 118 12 [1,4,0,10,0,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113466⟩, True.intro⟩, step113467⟩, True.intro⟩, True.intro⟩, step113468⟩, True.intro⟩, step113469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113470 : Forces 14 118 13 [1,4,0,10,0,0,3,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113471 : Forces 14 118 13 [1,4,12,10,0,0,3,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150654 : Forces 14 118 14 [1,4,0,10,12,0,3,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150655 : Forces 14 118 14 [1,4,13,10,12,0,3,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step186800 : Forces 14 118 20 [1,4,0,10,12,13,3,11,7,0,9,6,2] [19] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186801 : Forces 14 118 20 [1,4,19,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step186802 : Forces 14 118 20 [1,4,0,10,12,13,3,11,7,19,9,6,2] [] Required := by
  refine collision 5 9 9 12 34 ?_
  decide +kernel

theorem step186583 : Forces 14 118 19 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step186800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185717 : Forces 14 118 18 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step186583
  decide +kernel

theorem step183305 : Forces 14 118 17 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine advance 10 13 ?_ step185717
  decide +kernel

theorem step177692 : Forces 14 118 16 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step183305
  decide +kernel

theorem step168323 : Forces 14 118 15 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177692
  decide +kernel

theorem step150656 : Forces 14 118 14 [1,4,0,10,12,13,3,11,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step168323
  decide +kernel

theorem step150657 : Forces 14 118 14 [1,4,0,10,12,0,3,11,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step113472 : Forces 14 118 13 [1,4,0,10,12,0,3,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step150654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150655⟩, True.intro⟩, True.intro⟩, step150656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113473 : Forces 14 118 13 [1,4,0,10,0,12,3,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113474 : Forces 14 118 13 [1,4,0,10,0,0,3,11,7,12,9,6,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step66848 : Forces 14 118 12 [1,4,0,10,0,0,3,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113471⟩, True.intro⟩, step113472⟩, step113473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66849 : Forces 14 118 12 [1,4,0,10,0,0,3,0,7,11,9,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step35086 : Forces 14 118 11 [1,4,0,10,0,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step66844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66845⟩, True.intro⟩, step66846⟩, step66847⟩, True.intro⟩, step66848⟩, True.intro⟩, step66849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66850 : Forces 14 118 12 [1,4,0,0,10,0,3,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66851 : Forces 14 118 12 [1,4,11,0,10,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113475 : Forces 14 118 13 [1,4,0,11,10,0,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113476 : Forces 14 118 13 [1,4,12,11,10,0,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113477 : Forces 14 118 13 [1,4,0,11,10,12,3,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113478 : Forces 14 118 13 [1,4,0,11,10,0,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113479 : Forces 14 118 13 [1,4,0,11,10,0,3,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step66852 : Forces 14 118 12 [1,4,0,11,10,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113476⟩, True.intro⟩, True.intro⟩, step113477⟩, True.intro⟩, step113478⟩, True.intro⟩, step113479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113480 : Forces 14 118 13 [1,4,0,0,10,11,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113481 : Forces 14 118 13 [1,4,12,0,10,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150658 : Forces 14 118 14 [1,4,0,12,10,11,3,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150659 : Forces 14 118 14 [1,4,13,12,10,11,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150660 : Forces 14 118 14 [1,4,0,12,10,11,3,13,7,0,9,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b35491aa40b51c528c34518828c2),(5,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step150661 : Forces 14 118 14 [1,4,0,12,10,11,3,0,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step113482 : Forces 14 118 13 [1,4,0,12,10,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step150658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150660⟩, True.intro⟩, step150661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113483 : Forces 14 118 13 [1,4,0,0,10,11,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113484 : Forces 14 118 13 [1,4,0,0,10,11,3,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step66853 : Forces 14 118 12 [1,4,0,0,10,11,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113481⟩, step113482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113483⟩, True.intro⟩, step113484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66854 : Forces 14 118 12 [1,4,0,0,10,0,3,11,7,0,9,6,2] [] Required := by
  refine priced 10002 [(741,p 0x1b354916a40a51c992628f2c518828c2),(370,p 0x54a52478c628b1c318818c2),(370,p 0x1529490e630b1c318818c2),(371,p 0x294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step66855 : Forces 14 118 12 [1,4,0,0,10,0,3,0,7,11,9,6,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step35087 : Forces 14 118 11 [1,4,0,0,10,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step66850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66851⟩, step66852⟩, True.intro⟩, step66853⟩, True.intro⟩, step66854⟩, True.intro⟩, step66855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66856 : Forces 14 118 12 [1,4,0,0,0,10,3,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step66857 : Forces 14 118 12 [1,4,11,0,0,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113485 : Forces 14 118 13 [1,4,0,11,0,10,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113486 : Forces 14 118 13 [1,4,12,11,0,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168324 : Forces 14 118 15 [1,4,0,11,12,10,3,0,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168325 : Forces 14 118 15 [1,4,14,11,12,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step168326 : Forces 14 118 15 [1,4,0,11,12,10,3,14,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168327 : Forces 14 118 15 [1,4,0,11,12,10,3,0,7,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step150662 : Forces 14 118 14 [1,4,0,11,12,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step168324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168326⟩, True.intro⟩, step168327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113487 : Forces 14 118 13 [1,4,0,11,12,10,3,0,7,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step150662
  decide +kernel

theorem step113488 : Forces 14 118 13 [1,4,0,11,0,10,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113489 : Forces 14 118 13 [1,4,0,11,0,10,3,0,7,12,9,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x2a4a0e25061e394824418820c2),(333,p 0x264a0e21061e394824418820c2),(667,p 0x44841c394a1c318818c2)] ?_
  decide +kernel

theorem step66858 : Forces 14 118 12 [1,4,0,11,0,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113486⟩, True.intro⟩, step113487⟩, True.intro⟩, True.intro⟩, step113488⟩, True.intro⟩, step113489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113490 : Forces 14 118 13 [1,4,0,0,11,10,3,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113491 : Forces 14 118 13 [1,4,12,0,11,10,3,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168328 : Forces 14 118 15 [1,4,0,12,11,10,3,0,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183306 : Forces 14 118 17 [1,4,14,12,11,10,3,0,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step183307 : Forces 14 118 17 [1,4,14,12,11,10,3,16,7,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step183308 : Forces 14 118 17 [1,4,14,12,11,10,3,0,7,16,9,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step177693 : Forces 14 118 16 [1,4,14,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step183306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183307⟩, True.intro⟩, step183308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168329 : Forces 14 118 15 [1,4,14,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177693
  decide +kernel

theorem step168330 : Forces 14 118 15 [1,4,0,12,11,10,3,14,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168331 : Forces 14 118 15 [1,4,0,12,11,10,3,0,7,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step150663 : Forces 14 118 14 [1,4,0,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step168328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168330⟩, True.intro⟩, step168331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113492 : Forces 14 118 13 [1,4,0,12,11,10,3,0,7,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step150663
  decide +kernel

theorem step113493 : Forces 14 118 13 [1,4,0,0,11,10,3,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113494 : Forces 14 118 13 [1,4,0,0,11,10,3,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step66859 : Forces 14 118 12 [1,4,0,0,11,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step113490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113491⟩, step113492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113493⟩, True.intro⟩, step113494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66860 : Forces 14 118 12 [1,4,0,0,0,10,3,11,7,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51c528c4d12c518828c2),(1905,p 0x52942c91c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step66861 : Forces 14 118 12 [1,4,0,0,0,10,3,0,7,11,9,6,2] [] Required := by
  refine priced 99 [(2,p 0x54a41c4a0c44f2c418820c2),(9,p 0x4c941c4a0c3cf24418820c2),(2,p 0x4c941c4a0c3cd24418820c2),(1,p 0x4c941c420c3cb24318818c2),(5,p 0x22420e3c91c318818c2)] ?_
  decide +kernel

theorem step35088 : Forces 14 118 11 [1,4,0,0,0,10,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step66856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66857⟩, step66858⟩, step66859⟩, True.intro⟩, True.intro⟩, step66860⟩, True.intro⟩, step66861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35089 : Forces 14 118 11 [1,4,0,0,0,0,3,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step35090 : Forces 14 118 11 [1,4,0,0,0,0,3,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step18621 : Forces 14 118 10 [1,4,0,0,0,0,3,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step35084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35085⟩, step35086⟩, step35087⟩, step35088⟩, True.intro⟩, step35089⟩, True.intro⟩, step35090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18622 : Forces 14 118 10 [1,4,0,0,0,0,3,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step35091 : Forces 14 118 11 [1,4,9,0,0,0,3,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step35092 : Forces 14 118 11 [1,4,9,10,0,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step66862 : Forces 14 118 12 [1,4,9,0,10,0,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step66863 : Forces 14 118 12 [1,4,9,11,10,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step66864 : Forces 14 118 12 [1,4,9,0,10,11,3,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66865 : Forces 14 118 12 [1,4,9,0,10,0,3,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113495 : Forces 14 118 13 [1,4,9,0,10,0,3,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113496 : Forces 14 118 13 [1,4,9,12,10,0,3,0,11,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step183309 : Forces 14 118 17 [1,4,9,0,10,12,3,0,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183310 : Forces 14 118 17 [1,4,9,16,10,12,3,0,11,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step183311 : Forces 14 118 17 [1,4,9,0,10,12,3,16,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step183312 : Forces 14 118 17 [1,4,9,0,10,12,3,0,11,7,16,6,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step177694 : Forces 14 118 16 [1,4,9,0,10,12,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step183309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183311⟩, True.intro⟩, True.intro⟩, step183312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168332 : Forces 14 118 15 [1,4,9,0,10,12,3,0,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step177694
  decide +kernel

theorem step150664 : Forces 14 118 14 [1,4,9,0,10,12,3,0,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168332
  decide +kernel

theorem step113497 : Forces 14 118 13 [1,4,9,0,10,12,3,0,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150664
  decide +kernel

theorem step113498 : Forces 14 118 13 [1,4,9,0,10,0,3,12,11,7,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x6cd5a85ad244731458841842082102),(2,p 0x73182108)] ?_
  decide +kernel

theorem step113499 : Forces 14 118 13 [1,4,9,0,10,0,3,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step66866 : Forces 14 118 12 [1,4,9,0,10,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step113495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113496⟩, True.intro⟩, step113497⟩, True.intro⟩, step113498⟩, True.intro⟩, True.intro⟩, step113499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66867 : Forces 14 118 12 [1,4,9,0,10,0,3,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35093 : Forces 14 118 11 [1,4,9,0,10,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66863⟩, True.intro⟩, step66864⟩, True.intro⟩, step66865⟩, step66866⟩, True.intro⟩, step66867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35094 : Forces 14 118 11 [1,4,9,0,0,10,3,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35095 : Forces 14 118 11 [1,4,9,0,0,0,3,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35096 : Forces 14 118 11 [1,4,9,0,0,0,3,0,10,7,0,6,2] [] Required := by
  refine priced 10001 [(794,p 0x6cd5a86ad254a41c9a278a41852082902),(317,p 0x6cd5a85ad254941c89e58841842082102),(476,p 0x5ad644841c7962108),(159,p 0x2d6b1e294a)] ?_
  decide +kernel

theorem step35097 : Forces 14 118 11 [1,4,9,0,0,0,3,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a278a41852082902),(357,p 0x154c941c89e58841842082102),(358,p 0x5532507227962106)] ?_
  decide +kernel

theorem step18623 : Forces 14 118 10 [1,4,9,0,0,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35092⟩, step35093⟩, step35094⟩, True.intro⟩, step35095⟩, step35096⟩, True.intro⟩, step35097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18624 : Forces 14 118 10 [1,4,0,9,0,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step35098 : Forces 14 118 11 [1,4,0,0,9,0,3,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66868 : Forces 14 118 12 [1,4,10,0,9,0,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step66869 : Forces 14 118 12 [1,4,10,11,9,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step66870 : Forces 14 118 12 [1,4,10,0,9,11,3,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66871 : Forces 14 118 12 [1,4,10,0,9,0,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step113500 : Forces 14 118 13 [1,4,10,0,9,0,3,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113501 : Forces 14 118 13 [1,4,10,12,9,0,3,0,11,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step113502 : Forces 14 118 13 [1,4,10,0,9,12,3,0,11,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113503 : Forces 14 118 13 [1,4,10,0,9,0,3,12,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113504 : Forces 14 118 13 [1,4,10,0,9,0,3,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step66872 : Forces 14 118 12 [1,4,10,0,9,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step113500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113501⟩, True.intro⟩, step113502⟩, True.intro⟩, step113503⟩, True.intro⟩, True.intro⟩, step113504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66873 : Forces 14 118 12 [1,4,10,0,9,0,3,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35099 : Forces 14 118 11 [1,4,10,0,9,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66869⟩, True.intro⟩, step66870⟩, True.intro⟩, step66871⟩, step66872⟩, True.intro⟩, step66873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35100 : Forces 14 118 11 [1,4,0,10,9,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step66874 : Forces 14 118 12 [1,4,0,0,9,10,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step113505 : Forces 14 118 13 [1,4,11,0,9,10,3,0,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step113506 : Forces 14 118 13 [1,4,11,12,9,10,3,0,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step113507 : Forces 14 118 13 [1,4,11,0,9,10,3,12,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113508 : Forces 14 118 13 [1,4,11,0,9,10,3,0,12,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step113509 : Forces 14 118 13 [1,4,11,0,9,10,3,0,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step66875 : Forces 14 118 12 [1,4,11,0,9,10,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step113505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113507⟩, step113508⟩, True.intro⟩, step113509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66876 : Forces 14 118 12 [1,4,0,11,9,10,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(513,p 0x1b356a36a948389418420a2c518828c2),(513,p 0x1b356a2ea948388418420a2c418820c2),(256,p 0xd9ab5174c941c420c2c418820c2)] ?_
  decide +kernel

theorem step66877 : Forces 14 118 12 [1,4,0,0,9,10,3,11,0,7,0,6,2] [] Required := by
  refine priced 10000 [(816,p 0x1b356a2e5250292712930f2c418820c2),(408,p 0xd9ab515292812938d24418820c2),(409,p 0x6cb5a8a92940b1c318818c2),(204,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step66878 : Forces 14 118 12 [1,4,0,0,9,10,3,0,11,7,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x366ad435692a520e290610828f2c518828c2),(323,p 0x366ad435692a520e250610828f2c518828c2),(322,p 0x6cb5a889083891c318818c2)] ?_
  decide +kernel

theorem step66879 : Forces 14 118 12 [1,4,0,0,9,10,3,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35101 : Forces 14 118 11 [1,4,0,0,9,10,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66875⟩, step66876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66877⟩, step66878⟩, True.intro⟩, step66879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66880 : Forces 14 118 12 [1,4,0,0,9,0,3,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step66881 : Forces 14 118 12 [1,4,11,0,9,0,3,10,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step66882 : Forces 14 118 12 [1,4,0,11,9,0,3,10,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a0524e44831439882c418820c2)] ?_
  decide +kernel

theorem step66883 : Forces 14 118 12 [1,4,0,0,9,11,3,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a2e5250292712930f2c418820c2),(527,p 0xd9ab515292814938d24418820c2),(526,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step66884 : Forces 14 118 12 [1,4,0,0,9,0,3,10,11,7,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step66885 : Forces 14 118 12 [1,4,0,0,9,0,3,10,0,7,11,6,2] [] Required := by
  refine priced 13 [(1,p 0xd94940a49c890628f2c518828c2),(1,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step35102 : Forces 14 118 11 [1,4,0,0,9,0,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66881⟩, step66882⟩, True.intro⟩, step66883⟩, True.intro⟩, True.intro⟩, step66884⟩, True.intro⟩, step66885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35103 : Forces 14 118 11 [1,4,0,0,9,0,3,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c990628f2c518828c2),(370,p 0x6cd5a86ad254a41c990628d2c418820c2),(370,p 0x631818c6)] ?_
  decide +kernel

theorem step35104 : Forces 14 118 11 [1,4,0,0,9,0,3,0,0,7,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18625 : Forces 14 118 10 [1,4,0,0,9,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35099⟩, step35100⟩, True.intro⟩, step35101⟩, True.intro⟩, step35102⟩, step35103⟩, True.intro⟩, step35104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35105 : Forces 14 118 11 [1,4,0,0,0,9,3,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step66886 : Forces 14 118 12 [1,4,10,0,0,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step66887 : Forces 14 118 12 [1,4,10,11,0,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8aa64a0e21061e2948),(1666,p 0x4c8420294a),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step150665 : Forces 14 118 14 [1,4,10,0,11,9,3,0,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step150666 : Forces 14 118 14 [1,4,10,13,11,9,3,0,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150667 : Forces 14 118 14 [1,4,10,0,11,9,3,13,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x16b5894a42108),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step150668 : Forces 14 118 14 [1,4,10,0,11,9,3,0,13,7,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150669 : Forces 14 118 14 [1,4,10,0,11,9,3,0,0,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step113510 : Forces 14 118 13 [1,4,10,0,11,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step150665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150667⟩, step150668⟩, True.intro⟩, step150669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66888 : Forces 14 118 12 [1,4,10,0,11,9,3,0,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113510
  decide +kernel

theorem step66889 : Forces 14 118 12 [1,4,10,0,0,9,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step66890 : Forces 14 118 12 [1,4,10,0,0,9,3,0,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step66891 : Forces 14 118 12 [1,4,10,0,0,9,3,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdaa4a0e21061e78841842082102),(1429,p 0x2a99083884187962106)] ?_
  decide +kernel

theorem step35106 : Forces 14 118 11 [1,4,10,0,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66887⟩, step66888⟩, True.intro⟩, True.intro⟩, step66889⟩, step66890⟩, True.intro⟩, step66891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66892 : Forces 14 118 12 [1,4,0,10,0,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66893 : Forces 14 118 12 [1,4,11,10,0,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad46d529071483111ca40c51852882942),(666,p 0x6cd5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step66894 : Forces 14 118 12 [1,4,0,10,11,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(513,p 0x1b356a36a948389418420a2c518828c2),(513,p 0x1b356a2ea948388418420a2c418820c2),(256,p 0xd9ab5174c941c420c2c418820c2)] ?_
  decide +kernel

theorem step66895 : Forces 14 118 12 [1,4,0,10,0,9,3,11,0,7,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x366ad46cb4a0524e292626414834618830c2),(371,p 0x366ad45ca4a0524e252622394824418820c2),(925,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step66896 : Forces 14 118 12 [1,4,0,10,0,9,3,0,11,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step66897 : Forces 14 118 12 [1,4,0,10,0,9,3,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdaa4a0e21061e394824418820c2),(1429,p 0xaa6420e21061e294824318818c2)] ?_
  decide +kernel

theorem step35107 : Forces 14 118 11 [1,4,0,10,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66893⟩, True.intro⟩, step66894⟩, True.intro⟩, True.intro⟩, step66895⟩, step66896⟩, True.intro⟩, step66897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66898 : Forces 14 118 12 [1,4,0,0,10,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step150670 : Forces 14 118 14 [1,4,11,0,10,9,3,0,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step150671 : Forces 14 118 14 [1,4,11,13,10,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step150672 : Forces 14 118 14 [1,4,11,0,10,9,3,13,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step168333 : Forces 14 118 15 [1,4,11,0,10,9,3,0,13,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168334 : Forces 14 118 15 [1,4,11,14,10,9,3,0,13,7,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab49729071483094144208)] ?_
  decide +kernel

theorem step168335 : Forces 14 118 15 [1,4,11,0,10,9,3,14,13,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step168336 : Forces 14 118 15 [1,4,11,0,10,9,3,0,13,7,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step150673 : Forces 14 118 14 [1,4,11,0,10,9,3,0,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step168333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168335⟩, True.intro⟩, True.intro⟩, step168336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150674 : Forces 14 118 14 [1,4,11,0,10,9,3,0,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step113511 : Forces 14 118 13 [1,4,11,0,10,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step150670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150672⟩, step150673⟩, True.intro⟩, step150674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66899 : Forces 14 118 12 [1,4,11,0,10,9,3,0,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113511
  decide +kernel

theorem step66900 : Forces 14 118 12 [1,4,0,11,10,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(513,p 0x1b356a36a948389418420a2c518828c2),(513,p 0x1b356a2ea948388418420a2c418820c2),(256,p 0xd9ab5174c941c420c2c418820c2)] ?_
  decide +kernel

theorem step66901 : Forces 14 118 12 [1,4,0,0,10,9,3,11,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a2e5250292712930f2c418820c2),(527,p 0xd9ab515292814938d24418820c2),(526,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step66902 : Forces 14 118 12 [1,4,0,0,10,9,3,0,11,7,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x366ad435692a520e290610828f2c518828c2),(323,p 0x366ad435692a520e250610828f2c518828c2),(322,p 0x6cb5a889083891c318818c2)] ?_
  decide +kernel

theorem step66903 : Forces 14 118 12 [1,4,0,0,10,9,3,0,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step35108 : Forces 14 118 11 [1,4,0,0,10,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step66898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66899⟩, step66900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66901⟩, step66902⟩, True.intro⟩, step66903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35109 : Forces 14 118 11 [1,4,0,0,0,9,3,10,0,7,0,6,2] [] Required := by
  refine priced 10001 [(698,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(697,p 0x366ad454a4a04a4e3cd24418820c2),(233,p 0x365ad45494a04a4e3c91c318818c2),(232,p 0x529418c6)] ?_
  decide +kernel

theorem step66904 : Forces 14 118 12 [1,4,0,0,0,9,3,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150675 : Forces 14 118 14 [1,4,11,0,0,9,3,0,10,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step150676 : Forces 14 118 14 [1,4,11,13,0,9,3,0,10,7,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a1ab49529071483111ca40a51852882942),(357,p 0x6cd5a86ad254a41c4a0c3c72902946),(358,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168337 : Forces 14 118 15 [1,4,11,0,13,9,3,0,10,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168338 : Forces 14 118 15 [1,4,11,14,13,9,3,0,10,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step168339 : Forces 14 118 15 [1,4,11,0,13,9,3,14,10,7,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step168340 : Forces 14 118 15 [1,4,11,0,13,9,3,0,10,7,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step150677 : Forces 14 118 14 [1,4,11,0,13,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step168337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168339⟩, True.intro⟩, True.intro⟩, step168340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150678 : Forces 14 118 14 [1,4,11,0,0,9,3,13,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150679 : Forces 14 118 14 [1,4,11,0,0,9,3,0,10,7,13,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e21061e58841842082102),(1428,p 0x1121071e2108)] ?_
  decide +kernel

theorem step113512 : Forces 14 118 13 [1,4,11,0,0,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step150675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150676⟩, step150677⟩, True.intro⟩, True.intro⟩, step150678⟩, True.intro⟩, True.intro⟩, step150679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66905 : Forces 14 118 12 [1,4,11,0,0,9,3,0,10,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step113512
  decide +kernel

theorem step66906 : Forces 14 118 12 [1,4,0,11,0,9,3,0,10,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step66907 : Forces 14 118 12 [1,4,0,0,11,9,3,0,10,7,0,6,2] [] Required := by
  refine priced 10002 [(645,p 0x366ad435692a520e290610828f2c518828c2),(323,p 0x366ad435692a520e250610828f2c518828c2),(322,p 0x6cb5a889083891c318818c2)] ?_
  decide +kernel

theorem step66908 : Forces 14 118 12 [1,4,0,0,0,9,3,11,10,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step66909 : Forces 14 118 12 [1,4,0,0,0,9,3,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step35110 : Forces 14 118 11 [1,4,0,0,0,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step66904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66905⟩, step66906⟩, step66907⟩, True.intro⟩, True.intro⟩, step66908⟩, True.intro⟩, True.intro⟩, step66909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35111 : Forces 14 118 11 [1,4,0,0,0,9,3,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(550,p 0x1b54941c4a0c44f24418820c2),(240,p 0x1754941c420c3cd24418820c2),(413,p 0x1554941c420c3cd24418820c2),(172,p 0x154c841c420c3cd24418820c2),(68,p 0x1544841c420c3cd24418820c2),(172,p 0x1544841c420c3cd1c318818c2),(275,p 0x2a42103c91c318818c2)] ?_
  decide +kernel

theorem step18626 : Forces 14 118 10 [1,4,0,0,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35106⟩, step35107⟩, step35108⟩, True.intro⟩, True.intro⟩, step35109⟩, step35110⟩, True.intro⟩, step35111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18627 : Forces 14 118 10 [1,4,0,0,0,0,3,9,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step18628 : Forces 14 118 10 [1,4,0,0,0,0,3,0,9,7,0,6,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step18629 : Forces 14 118 10 [1,4,0,0,0,0,3,0,0,7,9,6,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step9462 : Forces 14 118 9 [1,4,0,0,0,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step18622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18623⟩, step18624⟩, step18625⟩, step18626⟩, True.intro⟩, step18627⟩, step18628⟩, True.intro⟩, step18629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3970 : Forces 14 118 8 [1,4,0,0,0,0,3,0,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9462
  decide +kernel

end Pure14L118
