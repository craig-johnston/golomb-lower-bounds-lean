import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10794 : Forces 14 118 9 [1,0,0,4,0,0,6,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37712 : Forces 14 118 11 [1,8,0,4,0,0,6,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37713 : Forces 14 118 11 [1,8,10,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step37714 : Forces 14 118 11 [1,8,0,4,10,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step37715 : Forces 14 118 11 [1,8,0,4,0,10,6,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step71063 : Forces 14 118 12 [1,8,0,4,0,0,6,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71064 : Forces 14 118 12 [1,8,11,4,0,0,6,10,7,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71065 : Forces 14 118 12 [1,8,0,4,11,0,6,10,7,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa48a520528e4c831441882c518828c2),(1,p 0x36d98a48a520528e4c831439882c518828c2),(1,p 0xd94a50631820c6)] ?_
  decide +kernel

theorem step71066 : Forces 14 118 12 [1,8,0,4,0,11,6,10,7,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step71067 : Forces 14 118 12 [1,8,0,4,0,0,6,10,7,11,0,3,2] [] Required := by
  refine priced 10002 [(637,p 0xd9ab50d5a49a239482c518828c2),(441,p 0xd9ab50c5a499e39482c418820c2),(49,p 0x6cd5a889a294824418820c2),(98,p 0xd5ac89a294824418820c2),(50,p 0xd5ac896294824418820c2)] ?_
  decide +kernel

theorem step71068 : Forces 14 118 12 [1,8,0,4,0,0,6,10,7,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37716 : Forces 14 118 11 [1,8,0,4,0,0,6,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step71063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71064⟩, True.intro⟩, step71065⟩, step71066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71067⟩, step71068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37717 : Forces 14 118 11 [1,8,0,4,0,0,6,0,7,10,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad25ca41c9a2394834518828c2),(257,p 0x6cd5a86ad254a41c99e31482c418820c2),(256,p 0x10840631818c6)] ?_
  decide +kernel

theorem step71069 : Forces 14 118 12 [1,8,0,4,0,0,6,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71070 : Forces 14 118 12 [1,8,11,4,0,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71071 : Forces 14 118 12 [1,8,0,4,11,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117782 : Forces 14 118 13 [1,8,0,4,0,11,6,0,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117783 : Forces 14 118 13 [1,8,12,4,0,11,6,0,7,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117784 : Forces 14 118 13 [1,8,0,4,12,11,6,0,7,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step169575 : Forces 14 118 15 [1,8,0,4,0,11,6,12,7,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169576 : Forces 14 118 15 [1,8,14,4,0,11,6,12,7,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169577 : Forces 14 118 15 [1,8,0,4,14,11,6,12,7,0,10,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step169578 : Forces 14 118 15 [1,8,0,4,0,11,6,12,7,14,10,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step152542 : Forces 14 118 14 [1,8,0,4,0,11,6,12,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step169575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169576⟩, True.intro⟩, step169577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117785 : Forces 14 118 13 [1,8,0,4,0,11,6,12,7,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152542
  decide +kernel

theorem step117786 : Forces 14 118 13 [1,8,0,4,0,11,6,0,7,12,10,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71072 : Forces 14 118 12 [1,8,0,4,0,11,6,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step117782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117783⟩, True.intro⟩, step117784⟩, True.intro⟩, True.intro⟩, step117785⟩, True.intro⟩, step117786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117787 : Forces 14 118 13 [1,8,0,4,0,0,6,11,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step117788 : Forces 14 118 13 [1,8,12,4,0,0,6,11,7,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step117789 : Forces 14 118 13 [1,8,0,4,12,0,6,11,7,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48a520528e4c831439882c518828c2),(1,p 0x14a50731820c6)] ?_
  decide +kernel

theorem step117790 : Forces 14 118 13 [1,8,0,4,0,12,6,11,7,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step117791 : Forces 14 118 13 [1,8,0,4,0,0,6,11,7,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step71073 : Forces 14 118 12 [1,8,0,4,0,0,6,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step117787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117788⟩, True.intro⟩, step117789⟩, step117790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71074 : Forces 14 118 12 [1,8,0,4,0,0,6,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37718 : Forces 14 118 11 [1,8,0,4,0,0,6,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step71069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71070⟩, True.intro⟩, step71071⟩, step71072⟩, True.intro⟩, step71073⟩, True.intro⟩, step71074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20329 : Forces 14 118 10 [1,8,0,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step37712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37713⟩, True.intro⟩, step37714⟩, step37715⟩, True.intro⟩, step37716⟩, True.intro⟩, step37717⟩, step37718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10795 : Forces 14 118 9 [1,8,0,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20329
  decide +kernel

theorem step10796 : Forces 14 118 9 [1,0,8,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step10797 : Forces 14 118 9 [1,0,0,4,8,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step10798 : Forces 14 118 9 [1,0,0,4,0,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step10799 : Forces 14 118 9 [1,0,0,4,0,0,6,8,7,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10800 : Forces 14 118 9 [1,0,0,4,0,0,6,0,7,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4b9483934472906962882),(1,p 0x6cd5a8a9283913c62904922082)] ?_
  decide +kernel

theorem step10801 : Forces 14 118 9 [1,0,0,4,0,0,6,0,7,0,8,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd524a9283933c72905962882),(555,p 0x6cc524a9283933c72905922082),(556,p 0xa528992838f2c529048a1082)] ?_
  decide +kernel

theorem step4615 : Forces 14 118 8 [1,0,0,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10795⟩, step10796⟩, True.intro⟩, step10797⟩, step10798⟩, True.intro⟩, step10799⟩, True.intro⟩, step10800⟩, step10801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4616 : Forces 14 118 8 [1,0,0,4,0,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step4617 : Forces 14 118 8 [1,0,0,4,0,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(484,p 0xdb6a9283933c72905922082),(81,p 0xdb6a9283913c62905922082),(645,p 0xdae99283913c62905922082),(403,p 0xaa6990838f2c529048a1082),(242,p 0xaa6890838f2c529038a1082),(403,p 0xaa6890838d2c529038a1082),(81,p 0x26890838d2c529038a1082),(242,p 0x1321080a1082)] ?_
  decide +kernel

theorem step4618 : Forces 14 118 8 [1,0,0,4,0,0,0,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a505534472906962882),(2,p 0x36daa52504d13c62904922082),(2,p 0xdaa99294113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
