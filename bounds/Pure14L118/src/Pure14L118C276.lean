import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29012 : Forces 14 118 11 [1,3,0,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step29013 : Forces 14 118 11 [1,3,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step53619 : Forces 14 118 12 [1,3,0,10,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53620 : Forces 14 118 12 [1,3,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93195 : Forces 14 118 13 [1,3,0,10,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93196 : Forces 14 118 13 [1,3,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162658 : Forces 14 118 15 [1,3,0,10,11,12,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162659 : Forces 14 118 15 [1,3,14,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step162660 : Forces 14 118 15 [1,3,0,10,11,12,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step162661 : Forces 14 118 15 [1,3,0,10,11,12,5,0,9,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136209 : Forces 14 118 14 [1,3,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162660⟩, True.intro⟩, step162661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93197 : Forces 14 118 13 [1,3,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136209
  decide +kernel

theorem step93198 : Forces 14 118 13 [1,3,0,10,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step93199 : Forces 14 118 13 [1,3,0,10,11,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step53621 : Forces 14 118 12 [1,3,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93196⟩, True.intro⟩, True.intro⟩, step93197⟩, True.intro⟩, step93198⟩, True.intro⟩, step93199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93200 : Forces 14 118 13 [1,3,0,10,0,11,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step93201 : Forces 14 118 13 [1,3,12,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162662 : Forces 14 118 15 [1,3,0,10,12,11,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162663 : Forces 14 118 15 [1,3,14,10,12,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step162664 : Forces 14 118 15 [1,3,0,10,12,11,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step162665 : Forces 14 118 15 [1,3,0,10,12,11,5,0,9,14,7,6,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step136210 : Forces 14 118 14 [1,3,0,10,12,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162664⟩, True.intro⟩, step162665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93202 : Forces 14 118 13 [1,3,0,10,12,11,5,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136210
  decide +kernel

theorem step162666 : Forces 14 118 15 [1,3,0,10,0,11,5,12,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162667 : Forces 14 118 15 [1,3,14,10,0,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step186476 : Forces 14 118 19 [1,3,0,10,14,11,5,12,9,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186477 : Forces 14 118 19 [1,3,18,10,14,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step186478 : Forces 14 118 19 [1,3,0,10,14,11,5,12,9,18,7,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step185139 : Forces 14 118 18 [1,3,0,10,14,11,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step186476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181248 : Forces 14 118 17 [1,3,0,10,14,11,5,12,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step185139
  decide +kernel

theorem step174501 : Forces 14 118 16 [1,3,0,10,14,11,5,12,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181248
  decide +kernel

theorem step162668 : Forces 14 118 15 [1,3,0,10,14,11,5,12,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174501
  decide +kernel

theorem step162669 : Forces 14 118 15 [1,3,0,10,0,11,5,12,9,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step136211 : Forces 14 118 14 [1,3,0,10,0,11,5,12,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162667⟩, True.intro⟩, step162668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93203 : Forces 14 118 13 [1,3,0,10,0,11,5,12,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136211
  decide +kernel

theorem step93204 : Forces 14 118 13 [1,3,0,10,0,11,5,0,9,12,7,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53622 : Forces 14 118 12 [1,3,0,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93201⟩, True.intro⟩, step93202⟩, True.intro⟩, True.intro⟩, step93203⟩, True.intro⟩, step93204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93205 : Forces 14 118 13 [1,3,0,10,0,0,5,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step93206 : Forces 14 118 13 [1,3,12,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162670 : Forces 14 118 15 [1,3,0,10,12,0,5,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162671 : Forces 14 118 15 [1,3,14,10,12,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x1b294922398a),(2222,p 0xa528398c),(2223,p 0x5294)] ?_
  decide +kernel

theorem step185140 : Forces 14 118 18 [1,3,0,10,12,14,5,11,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185141 : Forces 14 118 18 [1,3,17,10,12,14,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185142 : Forces 14 118 18 [1,3,0,10,12,14,5,11,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181249 : Forces 14 118 17 [1,3,0,10,12,14,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174502 : Forces 14 118 16 [1,3,0,10,12,14,5,11,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181249
  decide +kernel

theorem step162672 : Forces 14 118 15 [1,3,0,10,12,14,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174502
  decide +kernel

theorem step162673 : Forces 14 118 15 [1,3,0,10,12,0,5,11,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step136212 : Forces 14 118 14 [1,3,0,10,12,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162671⟩, True.intro⟩, True.intro⟩, step162672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93207 : Forces 14 118 13 [1,3,0,10,12,0,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136212
  decide +kernel

theorem step162674 : Forces 14 118 15 [1,3,0,10,0,12,5,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162675 : Forces 14 118 15 [1,3,14,10,0,12,5,11,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step186479 : Forces 14 118 19 [1,3,0,10,14,12,5,11,9,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186480 : Forces 14 118 19 [1,3,18,10,14,12,5,11,9,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step186481 : Forces 14 118 19 [1,3,0,10,14,12,5,11,9,18,7,6,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step185143 : Forces 14 118 18 [1,3,0,10,14,12,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step186479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181250 : Forces 14 118 17 [1,3,0,10,14,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step185143
  decide +kernel

theorem step174503 : Forces 14 118 16 [1,3,0,10,14,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181250
  decide +kernel

theorem step162676 : Forces 14 118 15 [1,3,0,10,14,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174503
  decide +kernel

theorem step162677 : Forces 14 118 15 [1,3,0,10,0,12,5,11,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step136213 : Forces 14 118 14 [1,3,0,10,0,12,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162675⟩, True.intro⟩, step162676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93208 : Forces 14 118 13 [1,3,0,10,0,12,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136213
  decide +kernel

theorem step93209 : Forces 14 118 13 [1,3,0,10,0,0,5,11,9,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step53623 : Forces 14 118 12 [1,3,0,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93206⟩, True.intro⟩, step93207⟩, step93208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53624 : Forces 14 118 12 [1,3,0,10,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step29014 : Forces 14 118 11 [1,3,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step53619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53620⟩, True.intro⟩, step53621⟩, step53622⟩, True.intro⟩, step53623⟩, True.intro⟩, step53624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53625 : Forces 14 118 12 [1,3,0,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53626 : Forces 14 118 12 [1,3,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step93210 : Forces 14 118 13 [1,3,0,11,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step93211 : Forces 14 118 13 [1,3,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162678 : Forces 14 118 15 [1,3,0,11,10,12,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162679 : Forces 14 118 15 [1,3,14,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step181251 : Forces 14 118 17 [1,3,0,11,10,12,5,14,9,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181252 : Forces 14 118 17 [1,3,16,11,10,12,5,14,9,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181253 : Forces 14 118 17 [1,3,0,11,10,12,5,14,9,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174504 : Forces 14 118 16 [1,3,0,11,10,12,5,14,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step181251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162680 : Forces 14 118 15 [1,3,0,11,10,12,5,14,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174504
  decide +kernel

theorem step162681 : Forces 14 118 15 [1,3,0,11,10,12,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step136214 : Forces 14 118 14 [1,3,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162680⟩, True.intro⟩, step162681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93212 : Forces 14 118 13 [1,3,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136214
  decide +kernel

theorem step93213 : Forces 14 118 13 [1,3,0,11,10,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step93214 : Forces 14 118 13 [1,3,0,11,10,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step53627 : Forces 14 118 12 [1,3,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93211⟩, True.intro⟩, True.intro⟩, step93212⟩, True.intro⟩, step93213⟩, True.intro⟩, step93214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93215 : Forces 14 118 13 [1,3,0,0,10,11,5,0,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step93216 : Forces 14 118 13 [1,3,12,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162682 : Forces 14 118 15 [1,3,0,12,10,11,5,0,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162683 : Forces 14 118 15 [1,3,14,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step185144 : Forces 14 118 18 [1,3,0,12,10,11,5,14,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185145 : Forces 14 118 18 [1,3,17,12,10,11,5,14,9,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185146 : Forces 14 118 18 [1,3,0,12,10,11,5,14,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181254 : Forces 14 118 17 [1,3,0,12,10,11,5,14,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174505 : Forces 14 118 16 [1,3,0,12,10,11,5,14,9,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step181254
  decide +kernel

theorem step162684 : Forces 14 118 15 [1,3,0,12,10,11,5,14,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174505
  decide +kernel

theorem step162685 : Forces 14 118 15 [1,3,0,12,10,11,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step136215 : Forces 14 118 14 [1,3,0,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162684⟩, True.intro⟩, step162685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93217 : Forces 14 118 13 [1,3,0,12,10,11,5,0,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136215
  decide +kernel

theorem step93218 : Forces 14 118 13 [1,3,0,0,10,11,5,12,9,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step93219 : Forces 14 118 13 [1,3,0,0,10,11,5,0,9,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step53628 : Forces 14 118 12 [1,3,0,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93216⟩, step93217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93218⟩, True.intro⟩, step93219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93220 : Forces 14 118 13 [1,3,0,0,10,0,5,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step93221 : Forces 14 118 13 [1,3,12,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step162686 : Forces 14 118 15 [1,3,0,12,10,0,5,11,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162687 : Forces 14 118 15 [1,3,14,12,10,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x1b294922398a),(2222,p 0xa528398c),(2223,p 0x5294)] ?_
  decide +kernel

theorem step185147 : Forces 14 118 18 [1,3,0,12,10,14,5,11,9,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185148 : Forces 14 118 18 [1,3,17,12,10,14,5,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185149 : Forces 14 118 18 [1,3,0,12,10,14,5,11,9,17,7,6,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step181255 : Forces 14 118 17 [1,3,0,12,10,14,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step185147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174506 : Forces 14 118 16 [1,3,0,12,10,14,5,11,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step181255
  decide +kernel

theorem step162688 : Forces 14 118 15 [1,3,0,12,10,14,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step174506
  decide +kernel

theorem step162689 : Forces 14 118 15 [1,3,0,12,10,0,5,11,9,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step136216 : Forces 14 118 14 [1,3,0,12,10,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step162686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162687⟩, True.intro⟩, True.intro⟩, step162688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93222 : Forces 14 118 13 [1,3,0,12,10,0,5,11,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step136216
  decide +kernel

theorem step93223 : Forces 14 118 13 [1,3,0,0,10,12,5,11,9,0,7,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step93224 : Forces 14 118 13 [1,3,0,0,10,0,5,11,9,12,7,6,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step53629 : Forces 14 118 12 [1,3,0,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step93220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93221⟩, step93222⟩, True.intro⟩, step93223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53630 : Forces 14 118 12 [1,3,0,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step29015 : Forces 14 118 11 [1,3,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step53625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53626⟩, step53627⟩, True.intro⟩, step53628⟩, True.intro⟩, step53629⟩, True.intro⟩, step53630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29016 : Forces 14 118 11 [1,3,0,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step29017 : Forces 14 118 11 [1,3,0,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step29018 : Forces 14 118 11 [1,3,0,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step15408 : Forces 14 118 10 [1,3,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step29012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29013⟩, step29014⟩, step29015⟩, step29016⟩, True.intro⟩, step29017⟩, True.intro⟩, step29018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15409 : Forces 14 118 10 [1,3,0,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step1490 : Forces 14 118 7 [1,3,0,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db65a5055344f34518828c2),(2,p 0xdb6daa52504d13cd24418820c2),(2,p 0xdb6aa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1491 : Forces 14 118 7 [1,3,6,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(172,p 0x6db6d72d282a9a268c41862083102),(481,p 0x6db6d72d28269a268a41852082902),(69,p 0x6db6d729282689e68a41852082902),(446,p 0x6db65529282689a58841842082102),(172,p 0x6db5d525282289a48841842082102),(69,p 0x6d755325281e6962108),(1203,p 0x6d75494a479a294a),(103,p 0x1b5d525291a294a)] ?_
  decide +kernel

theorem step3219 : Forces 14 118 8 [1,3,0,6,0,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a9a2394834518828c2),(2,p 0x6db6d529282689e314824418820c2),(2,p 0x1b6d54c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3220 : Forces 14 118 8 [1,3,7,6,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(30,p 0x36db6d9a94155531ca40e51862883142),(31,p 0x36db6d9694155531ca40e51862883142),(427,p 0x36db6d9494154d118a40c51852882942),(183,p 0x36db6c9494134d118a40c51852882942),(183,p 0xdb6daa52504d14452902946),(122,p 0xdb6daa52504d13c52902946),(365,p 0x1b6d75494a089e314a),(244,p 0x1b6d55494a089e314a),(61,p 0x6b185494a479a294a),(366,p 0x6318)] ?_
  decide +kernel

theorem step3221 : Forces 14 118 8 [1,3,0,6,7,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 4999 [(345,p 0x36db6d9694154c8314398834518828c2),(172,p 0x36db6b9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step7450 : Forces 14 118 9 [1,3,0,6,0,7,0,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e622394834518828c2),(2,p 0x36db6a94941320e61e314824418820c2),(2,p 0xdb6aa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7451 : Forces 14 118 9 [1,3,8,6,0,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(165,p 0x1b6db6cb4a0a9273111ca40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51862883142),(165,p 0x1b6db5ca4a0890730f18a40c51852882942),(1208,p 0x36daea9494111ce61a2948),(275,p 0xdb6aaa4a50447398314a),(110,p 0x36baaa92940739c294a),(275,p 0x36baa992940739c294a)] ?_
  decide +kernel

theorem step7452 : Forces 14 118 9 [1,3,0,6,8,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(83,p 0x1b6db6cd4a0b94730939449c844818840c2),(124,p 0x1b6db6cb4a0a92730839441c834618830c2),(578,p 0x1b6db6cb4a0a92730839439c834518828c2),(124,p 0x1b6db5ca4a0992730839439c834518828c2),(1033,p 0x325ad6)] ?_
  decide +kernel

theorem step7453 : Forces 14 118 9 [1,3,0,6,0,7,8,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(173,p 0x1b6db6cd4a06a4e35262a494844818840c2),(40,p 0x1b6db6cd4a05a4e292626494844818840c2),(200,p 0x1b6db54a4a04a4e25261e314824418820c2),(627,p 0xdb6daa525025271e314824418820c2),(200,p 0xdb6baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step7454 : Forces 14 118 9 [1,3,0,6,0,7,0,5,8,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7455 : Forces 14 118 9 [1,3,0,6,0,7,0,5,0,8,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x1b6cd5a8d9a941528e622414834618830c2),(833,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15410 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15411 : Forces 14 118 10 [1,3,9,6,0,7,0,5,0,0,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step15412 : Forces 14 118 10 [1,3,0,6,9,7,0,5,0,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15413 : Forces 14 118 10 [1,3,0,6,0,7,9,5,0,0,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(769,p 0x6cd62cdaa525025271e314824418820c2),(770,p 0xc6304a52)] ?_
  decide +kernel

theorem step15414 : Forces 14 118 10 [1,3,0,6,0,7,0,5,9,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15415 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,9,8,0,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ac58d628d9a941728e626414834618830c2),(322,p 0xd9ac58d628b94941320e61e31482c418820c2),(323,p 0xd9ac58d628a94941320e61e314824418820c2),(322,p 0xd9ac58d628a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step29019 : Forces 14 118 11 [1,3,0,6,0,7,0,5,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29020 : Forces 14 118 11 [1,3,10,6,0,7,0,5,0,0,8,9,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step29021 : Forces 14 118 11 [1,3,0,6,10,7,0,5,0,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step29022 : Forces 14 118 11 [1,3,0,6,0,7,10,5,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step29023 : Forces 14 118 11 [1,3,0,6,0,7,0,5,10,0,8,9,2] [] Required := by
  refine priced 102 [(4,p 0x1b35491aa41728e626414834618830c2),(1,p 0x1b35491aa41524e622414834618830c2),(2,p 0x1b2d4914a41320e61a314824418820c2),(5,p 0xb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step29024 : Forces 14 118 11 [1,3,0,6,0,7,0,5,0,10,8,9,2] [] Required := by
  refine priced 9997 [(61,p 0xd9a941728e622414834618830c2),(307,p 0xd9a941524e622414834618830c2),(61,p 0xd9a941524e62241482c418820c2),(859,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step15416 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step29019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29020⟩, True.intro⟩, step29021⟩, True.intro⟩, step29022⟩, True.intro⟩, step29023⟩, step29024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7456 : Forces 14 118 9 [1,3,0,6,0,7,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15411⟩, True.intro⟩, step15412⟩, True.intro⟩, step15413⟩, True.intro⟩, step15414⟩, step15415⟩, True.intro⟩, step15416⟩, True.intro⟩
  decide +kernel

theorem step15417 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15418 : Forces 14 118 10 [1,3,9,6,0,7,0,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(1429,p 0xdaea92941120e61a3148),(1428,p 0xcaaa92940f1ce61a2948),(1429,p 0x175494a439ce)] ?_
  decide +kernel

theorem step15419 : Forces 14 118 10 [1,3,0,6,9,7,0,5,0,0,0,8,2] [] Required := by
  refine priced 9997 [(139,p 0x6db6cd4a0a94730939441c834618830c2),(694,p 0x6db6cb4a0a92730839441c834618830c2),(278,p 0x6d525291e39cc)] ?_
  decide +kernel

theorem step15420 : Forces 14 118 10 [1,3,0,6,0,7,9,5,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step15421 : Forces 14 118 10 [1,3,0,6,0,7,0,5,9,0,0,8,2] [] Required := by
  refine priced 9997 [(379,p 0x6db35491aa41728e626414834618830c2),(113,p 0x6db35491aa41524e622414834618830c2),(38,p 0x6db2d4914a41324e61a314824418820c2),(644,p 0x6d7294914a41320e61a314824418820c2),(871,p 0x5ad6)] ?_
  decide +kernel

theorem step15422 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(159,p 0x6cd5a8d9a941728e626414834618830c2),(238,p 0x6cd5a8d9a941524e622414834618830c2),(793,p 0x6cd5a8a94941320e61e314824418820c2),(80,p 0x6cb5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step53631 : Forces 14 118 12 [1,3,0,6,0,7,0,5,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53632 : Forces 14 118 12 [1,3,11,6,0,7,0,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step53633 : Forces 14 118 12 [1,3,0,6,11,7,0,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step93225 : Forces 14 118 13 [1,3,0,6,0,7,11,5,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step93226 : Forces 14 118 13 [1,3,12,6,0,7,11,5,0,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step93227 : Forces 14 118 13 [1,3,0,6,12,7,11,5,0,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step93228 : Forces 14 118 13 [1,3,0,6,0,7,11,5,12,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step93229 : Forces 14 118 13 [1,3,0,6,0,7,11,5,0,12,9,8,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53634 : Forces 14 118 12 [1,3,0,6,0,7,11,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step93225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93226⟩, True.intro⟩, step93227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93228⟩, step93229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93230 : Forces 14 118 13 [1,3,0,6,0,7,0,5,11,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93231 : Forces 14 118 13 [1,3,12,6,0,7,0,5,11,0,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step93232 : Forces 14 118 13 [1,3,0,6,12,7,0,5,11,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step93233 : Forces 14 118 13 [1,3,0,6,0,7,12,5,11,0,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93234 : Forces 14 118 13 [1,3,0,6,0,7,0,5,11,12,9,8,2] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step53635 : Forces 14 118 12 [1,3,0,6,0,7,0,5,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step93230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93231⟩, True.intro⟩, step93232⟩, True.intro⟩, step93233⟩, True.intro⟩, True.intro⟩, step93234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53636 : Forces 14 118 12 [1,3,0,6,0,7,0,5,0,11,9,8,2] [] Required := by
  refine priced 10001 [(74,p 0xd9a941728e626414834618830c2),(257,p 0xd9a941524e622414834618830c2),(73,p 0xd9a941524e622414834518828c2),(37,p 0xb96941324e61e314824418820c2),(846,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step29025 : Forces 14 118 11 [1,3,0,6,0,7,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step53631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53632⟩, True.intro⟩, step53633⟩, True.intro⟩, step53634⟩, True.intro⟩, step53635⟩, step53636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15423 : Forces 14 118 10 [1,3,0,6,0,7,0,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29025
  decide +kernel

theorem step7457 : Forces 14 118 9 [1,3,0,6,0,7,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15418⟩, True.intro⟩, step15419⟩, True.intro⟩, step15420⟩, True.intro⟩, step15421⟩, step15422⟩, step15423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3222 : Forces 14 118 8 [1,3,0,6,0,7,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7451⟩, True.intro⟩, step7452⟩, True.intro⟩, step7453⟩, True.intro⟩, step7454⟩, step7455⟩, step7456⟩, step7457⟩, True.intro⟩
  decide +kernel

theorem step7458 : Forces 14 118 9 [1,3,0,6,0,0,7,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c9a2394834518828c2),(2,p 0x36db6a94940949c89e314824418820c2),(2,p 0x6db55325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7459 : Forces 14 118 9 [1,3,8,6,0,0,7,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step7460 : Forces 14 118 9 [1,3,0,6,8,0,7,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7461 : Forces 14 118 9 [1,3,0,6,0,8,7,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(173,p 0x1b6db6cd4a06a4e35262a494844818840c2),(40,p 0x1b6db6cd4a05a4e292626494844818840c2),(200,p 0x1b6db54a4a04a4e25261e314824418820c2),(627,p 0xdb6daa525025271e314824418820c2),(200,p 0xdb6baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step7462 : Forces 14 118 9 [1,3,0,6,0,0,7,5,8,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step7463 : Forces 14 118 9 [1,3,0,6,0,0,7,5,0,8,0,0,2] [] Required := by
  refine priced 10002 [(142,p 0x1b6cd5a8d9a940b49caa241482c518828c2),(158,p 0x1b6cd5a8b96940a49caa239482c518828c2),(348,p 0x1b6cd5a8b96940a49c8a239482c518828c2),(31,p 0x1b6cd5a8a94940a49c89e314824418820c2),(632,p 0x1b6cd5a8a94940949c89e314824418820c2),(32,p 0x1b6cb5a8a94940949c896294824418820c2)] ?_
  decide +kernel

theorem step7464 : Forces 14 118 9 [1,3,0,6,0,0,7,5,0,0,8,0,2] [] Required := by
  refine priced 10001 [(167,p 0x1b358b36d96940b49c9a241482c518828c2),(500,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step15424 : Forces 14 118 10 [1,3,0,6,0,0,7,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step15425 : Forces 14 118 10 [1,3,9,6,0,0,7,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step15426 : Forces 14 118 10 [1,3,0,6,9,0,7,5,0,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6db5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15427 : Forces 14 118 10 [1,3,0,6,0,9,7,5,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step15428 : Forces 14 118 10 [1,3,0,6,0,0,7,5,9,0,0,8,2] [] Required := by
  refine priced 10003 [(82,p 0x6db35491aa40b51caa641482c518828c2),(124,p 0x6db354916a40b51c9a641482c518828c2),(370,p 0x6db354916a40a51c9a641482c518828c2),(124,p 0x6db354916a40a51c9a239482c518828c2),(617,p 0x1b5ca52489a294824418820c2),(164,p 0x5ad6)] ?_
  decide +kernel

theorem step15429 : Forces 14 118 10 [1,3,0,6,0,0,7,5,0,9,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8c96940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step53637 : Forces 14 118 12 [1,3,0,6,0,0,7,5,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53638 : Forces 14 118 12 [1,3,11,6,0,0,7,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step53639 : Forces 14 118 12 [1,3,0,6,11,0,7,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step136217 : Forces 14 118 14 [1,3,0,6,0,11,7,5,0,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136218 : Forces 14 118 14 [1,3,13,6,0,11,7,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step136219 : Forces 14 118 14 [1,3,0,6,13,11,7,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136220 : Forces 14 118 14 [1,3,0,6,0,11,7,5,13,0,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136221 : Forces 14 118 14 [1,3,0,6,0,11,7,5,0,13,9,8,2] [] Required := by
  refine priced 10003 [(556,p 0x5ca4a0524e252622394824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93235 : Forces 14 118 13 [1,3,0,6,0,11,7,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step136217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136218⟩, True.intro⟩, step136219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136220⟩, step136221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53640 : Forces 14 118 12 [1,3,0,6,0,11,7,5,0,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step93235
  decide +kernel

theorem step53641 : Forces 14 118 12 [1,3,0,6,0,0,7,5,11,0,9,8,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a241482c518828c2),(513,p 0x5ca52489a294824418820c2),(256,p 0x318c)] ?_
  decide +kernel

theorem step53642 : Forces 14 118 12 [1,3,0,6,0,0,7,5,0,11,9,8,2] [] Required := by
  refine priced 10000 [(123,p 0xd96940a49c9a241482c518828c2),(371,p 0xd96940a49c9a239482c518828c2),(123,p 0xb94940a49c8a239482c518828c2),(741,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step29026 : Forces 14 118 11 [1,3,0,6,0,0,7,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step53637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53638⟩, True.intro⟩, step53639⟩, step53640⟩, True.intro⟩, True.intro⟩, step53641⟩, step53642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15430 : Forces 14 118 10 [1,3,0,6,0,0,7,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29026
  decide +kernel

theorem step7465 : Forces 14 118 9 [1,3,0,6,0,0,7,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15425⟩, True.intro⟩, step15426⟩, step15427⟩, True.intro⟩, True.intro⟩, step15428⟩, step15429⟩, step15430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3223 : Forces 14 118 8 [1,3,0,6,0,0,7,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7459⟩, True.intro⟩, step7460⟩, step7461⟩, True.intro⟩, True.intro⟩, step7462⟩, step7463⟩, step7464⟩, step7465⟩, True.intro⟩
  decide +kernel

end Pure14L118
