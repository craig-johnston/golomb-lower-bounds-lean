import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37908 : Forces 13 101 9 [1,4,0,0,0,0,3,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step37909 : Forces 13 101 9 [1,4,8,0,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step140189 : Forces 13 101 11 [1,4,0,8,0,0,3,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140190 : Forces 13 101 11 [1,4,10,8,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step217622 : Forces 13 101 12 [1,4,0,8,10,0,3,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217623 : Forces 13 101 12 [1,4,11,8,10,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step310580 : Forces 13 101 13 [1,4,0,8,10,11,3,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step310581 : Forces 13 101 13 [1,4,12,8,10,11,3,0,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step310582 : Forces 13 101 13 [1,4,0,8,10,11,3,12,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step310583 : Forces 13 101 13 [1,4,0,8,10,11,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217624 : Forces 13 101 12 [1,4,0,8,10,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step310580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310582⟩, step310583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310584 : Forces 13 101 13 [1,4,0,8,10,0,3,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310585 : Forces 13 101 13 [1,4,12,8,10,0,3,11,0,6,7,2] [] Required := by
  refine priced 8 [(1,p 0x64a4a04a4e4473143188),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step310586 : Forces 13 101 13 [1,4,0,8,10,12,3,11,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310587 : Forces 13 101 13 [1,4,0,8,10,0,3,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217625 : Forces 13 101 12 [1,4,0,8,10,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step310584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310585⟩, True.intro⟩, True.intro⟩, step310586⟩, True.intro⟩, True.intro⟩, step310587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310588 : Forces 13 101 13 [1,4,0,8,10,0,3,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310589 : Forces 13 101 13 [1,4,12,8,10,0,3,0,11,6,7,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step310590 : Forces 13 101 13 [1,4,0,8,10,12,3,0,11,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310591 : Forces 13 101 13 [1,4,0,8,10,0,3,12,11,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step217626 : Forces 13 101 12 [1,4,0,8,10,0,3,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step310588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310589⟩, True.intro⟩, True.intro⟩, step310590⟩, True.intro⟩, step310591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140191 : Forces 13 101 11 [1,4,0,8,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step217622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217623⟩, True.intro⟩, True.intro⟩, step217624⟩, True.intro⟩, step217625⟩, step217626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140192 : Forces 13 101 11 [1,4,0,8,0,10,3,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140193 : Forces 13 101 11 [1,4,0,8,0,0,3,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step217627 : Forces 13 101 12 [1,4,0,8,0,0,3,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217628 : Forces 13 101 12 [1,4,11,8,0,0,3,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step310592 : Forces 13 101 13 [1,4,0,8,11,0,3,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310593 : Forces 13 101 13 [1,4,12,8,11,0,3,0,10,6,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step310594 : Forces 13 101 13 [1,4,0,8,11,12,3,0,10,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310595 : Forces 13 101 13 [1,4,0,8,11,0,3,12,10,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step217629 : Forces 13 101 12 [1,4,0,8,11,0,3,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step310592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310593⟩, True.intro⟩, True.intro⟩, step310594⟩, True.intro⟩, step310595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310596 : Forces 13 101 13 [1,4,0,8,0,11,3,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step310597 : Forces 13 101 13 [1,4,12,8,0,11,3,0,10,6,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step310598 : Forces 13 101 13 [1,4,0,8,12,11,3,0,10,6,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step310599 : Forces 13 101 13 [1,4,0,8,0,11,3,12,10,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step217630 : Forces 13 101 12 [1,4,0,8,0,11,3,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step310596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310597⟩, True.intro⟩, step310598⟩, True.intro⟩, True.intro⟩, step310599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217631 : Forces 13 101 12 [1,4,0,8,0,0,3,11,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140194 : Forces 13 101 11 [1,4,0,8,0,0,3,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step217627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217628⟩, True.intro⟩, step217629⟩, step217630⟩, True.intro⟩, step217631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79729 : Forces 13 101 10 [1,4,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step140189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140190⟩, True.intro⟩, step140191⟩, step140192⟩, True.intro⟩, step140193⟩, step140194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37910 : Forces 13 101 9 [1,4,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step79729
  decide +kernel

theorem step140195 : Forces 13 101 11 [1,4,0,0,8,0,3,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140196 : Forces 13 101 11 [1,4,10,0,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step217632 : Forces 13 101 12 [1,4,0,10,8,0,3,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217633 : Forces 13 101 12 [1,4,11,10,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step310600 : Forces 13 101 13 [1,4,0,10,8,11,3,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step310601 : Forces 13 101 13 [1,4,12,10,8,11,3,0,0,6,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step310602 : Forces 13 101 13 [1,4,0,10,8,11,3,12,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step310603 : Forces 13 101 13 [1,4,0,10,8,11,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217634 : Forces 13 101 12 [1,4,0,10,8,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step310600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310602⟩, step310603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310604 : Forces 13 101 13 [1,4,0,10,8,0,3,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310605 : Forces 13 101 13 [1,4,12,10,8,0,3,11,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0xa4a4398c),(1,p 0x94a4398c),(1,p 0x4a52)] ?_
  decide +kernel

theorem step310606 : Forces 13 101 13 [1,4,0,10,8,12,3,11,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310607 : Forces 13 101 13 [1,4,0,10,8,0,3,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step217635 : Forces 13 101 12 [1,4,0,10,8,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step310604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310605⟩, True.intro⟩, True.intro⟩, step310606⟩, True.intro⟩, True.intro⟩, step310607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310608 : Forces 13 101 13 [1,4,0,10,8,0,3,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310609 : Forces 13 101 13 [1,4,12,10,8,0,3,0,11,6,7,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step310610 : Forces 13 101 13 [1,4,0,10,8,12,3,0,11,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310611 : Forces 13 101 13 [1,4,0,10,8,0,3,12,11,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step217636 : Forces 13 101 12 [1,4,0,10,8,0,3,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step310608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310609⟩, True.intro⟩, True.intro⟩, step310610⟩, True.intro⟩, step310611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140197 : Forces 13 101 11 [1,4,0,10,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step217632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217633⟩, True.intro⟩, True.intro⟩, step217634⟩, True.intro⟩, step217635⟩, step217636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140198 : Forces 13 101 11 [1,4,0,0,8,10,3,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140199 : Forces 13 101 11 [1,4,0,0,8,0,3,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step217637 : Forces 13 101 12 [1,4,0,0,8,0,3,0,10,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217638 : Forces 13 101 12 [1,4,11,0,8,0,3,0,10,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step310612 : Forces 13 101 13 [1,4,0,11,8,0,3,0,10,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310613 : Forces 13 101 13 [1,4,12,11,8,0,3,0,10,6,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step310614 : Forces 13 101 13 [1,4,0,11,8,12,3,0,10,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310615 : Forces 13 101 13 [1,4,0,11,8,0,3,12,10,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step217639 : Forces 13 101 12 [1,4,0,11,8,0,3,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step310612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310613⟩, True.intro⟩, True.intro⟩, step310614⟩, True.intro⟩, step310615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217640 : Forces 13 101 12 [1,4,0,0,8,11,3,0,10,6,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x13210710830d1c318818c2),(1666,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step217641 : Forces 13 101 12 [1,4,0,0,8,0,3,11,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140200 : Forces 13 101 11 [1,4,0,0,8,0,3,0,10,6,7,2] [] Required := by
  refine splitGap ?_ step217637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217638⟩, step217639⟩, True.intro⟩, step217640⟩, True.intro⟩, step217641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79730 : Forces 13 101 10 [1,4,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step140195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140196⟩, step140197⟩, True.intro⟩, step140198⟩, True.intro⟩, step140199⟩, step140200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37911 : Forces 13 101 9 [1,4,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step79730
  decide +kernel

theorem step140201 : Forces 13 101 11 [1,4,0,0,0,8,3,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step140202 : Forces 13 101 11 [1,4,10,0,0,8,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step310616 : Forces 13 101 13 [1,4,0,10,0,8,3,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310617 : Forces 13 101 13 [1,4,12,10,0,8,3,0,0,6,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xca6420e21061e3148),(1428,p 0x2a8908388418314a)] ?_
  decide +kernel

theorem step421008 : Forces 13 101 15 [1,4,0,10,12,8,3,0,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step421009 : Forces 13 101 15 [1,4,14,10,12,8,3,0,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step421010 : Forces 13 101 15 [1,4,0,10,12,8,3,14,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421011 : Forces 13 101 15 [1,4,0,10,12,8,3,0,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step382061 : Forces 13 101 14 [1,4,0,10,12,8,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step421008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421010⟩, step421011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310618 : Forces 13 101 13 [1,4,0,10,12,8,3,0,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step382061
  decide +kernel

theorem step310619 : Forces 13 101 13 [1,4,0,10,0,8,3,12,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step421012 : Forces 13 101 15 [1,4,0,10,0,8,3,0,12,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step421013 : Forces 13 101 15 [1,4,14,10,0,8,3,0,12,6,7,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step421014 : Forces 13 101 15 [1,4,0,10,14,8,3,0,12,6,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step421015 : Forces 13 101 15 [1,4,0,10,0,8,3,14,12,6,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step382062 : Forces 13 101 14 [1,4,0,10,0,8,3,0,12,6,7,2] [] Required := by
  refine splitGap ?_ step421012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421013⟩, True.intro⟩, step421014⟩, True.intro⟩, True.intro⟩, step421015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310620 : Forces 13 101 13 [1,4,0,10,0,8,3,0,12,6,7,2] [] Required := by
  refine advance 9 11 ?_ step382062
  decide +kernel

theorem step217642 : Forces 13 101 12 [1,4,0,10,0,8,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step310616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310617⟩, True.intro⟩, step310618⟩, True.intro⟩, True.intro⟩, step310619⟩, step310620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140203 : Forces 13 101 11 [1,4,0,10,0,8,3,0,0,6,7,2] [] Required := by
  refine advance 5 7 ?_ step217642
  decide +kernel

theorem step140204 : Forces 13 101 11 [1,4,0,0,10,8,3,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x551210710830b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step140205 : Forces 13 101 11 [1,4,0,0,0,8,3,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step140206 : Forces 13 101 11 [1,4,0,0,0,8,3,0,10,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step79731 : Forces 13 101 10 [1,4,0,0,0,8,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step140201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140202⟩, step140203⟩, step140204⟩, True.intro⟩, True.intro⟩, step140205⟩, step140206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37912 : Forces 13 101 9 [1,4,0,0,0,8,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step79731
  decide +kernel

theorem step140207 : Forces 13 101 11 [1,4,0,0,0,0,3,8,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step140208 : Forces 13 101 11 [1,4,10,0,0,0,3,8,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step310621 : Forces 13 101 13 [1,4,0,10,0,0,3,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310622 : Forces 13 101 13 [1,4,12,10,0,0,3,8,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step421016 : Forces 13 101 15 [1,4,0,10,12,0,3,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447336 : Forces 13 101 17 [1,4,14,10,12,0,3,8,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447337 : Forces 13 101 17 [1,4,14,10,12,16,3,8,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447338 : Forces 13 101 17 [1,4,14,10,12,0,3,8,16,6,7,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step439655 : Forces 13 101 16 [1,4,14,10,12,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step447336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447337⟩, True.intro⟩, True.intro⟩, step447338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421017 : Forces 13 101 15 [1,4,14,10,12,0,3,8,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step439655
  decide +kernel

theorem step421018 : Forces 13 101 15 [1,4,0,10,12,14,3,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421019 : Forces 13 101 15 [1,4,0,10,12,0,3,8,14,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step382063 : Forces 13 101 14 [1,4,0,10,12,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step421016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421017⟩, True.intro⟩, True.intro⟩, step421018⟩, True.intro⟩, True.intro⟩, step421019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310623 : Forces 13 101 13 [1,4,0,10,12,0,3,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step382063
  decide +kernel

theorem step310624 : Forces 13 101 13 [1,4,0,10,0,12,3,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310625 : Forces 13 101 13 [1,4,0,10,0,0,3,8,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step217643 : Forces 13 101 12 [1,4,0,10,0,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step310621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310622⟩, True.intro⟩, step310623⟩, step310624⟩, True.intro⟩, True.intro⟩, step310625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140209 : Forces 13 101 11 [1,4,0,10,0,0,3,8,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step217643
  decide +kernel

theorem step310626 : Forces 13 101 13 [1,4,0,0,10,0,3,8,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310627 : Forces 13 101 13 [1,4,12,0,10,0,3,8,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0xa9294073182108),(1,p 0x1294873182108)] ?_
  decide +kernel

theorem step421020 : Forces 13 101 15 [1,4,0,12,10,0,3,8,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447339 : Forces 13 101 17 [1,4,14,12,10,0,3,8,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447340 : Forces 13 101 17 [1,4,14,12,10,16,3,8,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447341 : Forces 13 101 17 [1,4,14,12,10,0,3,8,16,6,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step439656 : Forces 13 101 16 [1,4,14,12,10,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step447339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447340⟩, True.intro⟩, True.intro⟩, step447341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421021 : Forces 13 101 15 [1,4,14,12,10,0,3,8,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step439656
  decide +kernel

theorem step421022 : Forces 13 101 15 [1,4,0,12,10,14,3,8,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421023 : Forces 13 101 15 [1,4,0,12,10,0,3,8,14,6,7,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step382064 : Forces 13 101 14 [1,4,0,12,10,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step421020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421021⟩, True.intro⟩, True.intro⟩, step421022⟩, True.intro⟩, True.intro⟩, step421023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310628 : Forces 13 101 13 [1,4,0,12,10,0,3,8,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step382064
  decide +kernel

theorem step310629 : Forces 13 101 13 [1,4,0,0,10,12,3,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step310630 : Forces 13 101 13 [1,4,0,0,10,0,3,8,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step217644 : Forces 13 101 12 [1,4,0,0,10,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step310626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310627⟩, step310628⟩, True.intro⟩, step310629⟩, True.intro⟩, True.intro⟩, step310630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140210 : Forces 13 101 11 [1,4,0,0,10,0,3,8,0,6,7,2] [] Required := by
  refine advance 6 8 ?_ step217644
  decide +kernel

theorem step140211 : Forces 13 101 11 [1,4,0,0,0,10,3,8,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140212 : Forces 13 101 11 [1,4,0,0,0,0,3,8,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step79732 : Forces 13 101 10 [1,4,0,0,0,0,3,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step140207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140208⟩, step140209⟩, step140210⟩, step140211⟩, True.intro⟩, True.intro⟩, step140212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37913 : Forces 13 101 9 [1,4,0,0,0,0,3,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step79732
  decide +kernel

theorem step37914 : Forces 13 101 9 [1,4,0,0,0,0,3,0,8,6,7,2] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step16961 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step37908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37909⟩, step37910⟩, step37911⟩, step37912⟩, True.intro⟩, step37913⟩, step37914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16962 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step79733 : Forces 13 101 10 [1,4,7,0,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step79734 : Forces 13 101 10 [1,4,7,9,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step140213 : Forces 13 101 11 [1,4,7,0,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step140214 : Forces 13 101 11 [1,4,7,10,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step140215 : Forces 13 101 11 [1,4,7,0,9,10,3,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step140216 : Forces 13 101 11 [1,4,7,0,9,0,3,10,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0xa9294873182108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step382065 : Forces 13 101 14 [1,4,7,0,9,0,3,0,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step421024 : Forces 13 101 15 [1,4,7,13,9,0,3,0,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step439657 : Forces 13 101 16 [1,4,7,13,9,14,3,0,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439658 : Forces 13 101 16 [1,4,7,13,9,14,3,15,10,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step439659 : Forces 13 101 16 [1,4,7,13,9,14,3,0,10,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step421025 : Forces 13 101 15 [1,4,7,13,9,14,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step439657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439658⟩, True.intro⟩, step439659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421026 : Forces 13 101 15 [1,4,7,13,9,0,3,14,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step421027 : Forces 13 101 15 [1,4,7,13,9,0,3,0,10,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step382066 : Forces 13 101 14 [1,4,7,13,9,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step421024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421025⟩, True.intro⟩, step421026⟩, True.intro⟩, step421027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382067 : Forces 13 101 14 [1,4,7,0,9,13,3,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step382068 : Forces 13 101 14 [1,4,7,0,9,0,3,13,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step421028 : Forces 13 101 15 [1,4,7,0,9,0,3,0,10,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421029 : Forces 13 101 15 [1,4,7,14,9,0,3,0,10,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step421030 : Forces 13 101 15 [1,4,7,0,9,14,3,0,10,13,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step439660 : Forces 13 101 16 [1,4,7,0,9,0,3,14,10,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439661 : Forces 13 101 16 [1,4,7,15,9,0,3,14,10,13,6,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step439662 : Forces 13 101 16 [1,4,7,0,9,15,3,14,10,13,6,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step421031 : Forces 13 101 15 [1,4,7,0,9,0,3,14,10,13,6,2] [] Required := by
  refine splitGap ?_ step439660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439661⟩, True.intro⟩, step439662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382069 : Forces 13 101 14 [1,4,7,0,9,0,3,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step421028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421029⟩, True.intro⟩, step421030⟩, True.intro⟩, step421031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310631 : Forces 13 101 13 [1,4,7,0,9,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step382065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382066⟩, True.intro⟩, step382067⟩, True.intro⟩, step382068⟩, True.intro⟩, step382069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217645 : Forces 13 101 12 [1,4,7,0,9,0,3,0,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step310631
  decide +kernel

theorem step140217 : Forces 13 101 11 [1,4,7,0,9,0,3,0,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step217645
  decide +kernel

theorem step140218 : Forces 13 101 11 [1,4,7,0,9,0,3,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2689083863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step79735 : Forces 13 101 10 [1,4,7,0,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140214⟩, True.intro⟩, step140215⟩, True.intro⟩, step140216⟩, step140217⟩, step140218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79736 : Forces 13 101 10 [1,4,7,0,0,9,3,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step79737 : Forces 13 101 10 [1,4,7,0,0,0,3,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step140219 : Forces 13 101 11 [1,4,7,0,0,0,3,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step140220 : Forces 13 101 11 [1,4,7,10,0,0,3,0,9,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x193149264a0e44f1ca40a51852882942),(555,p 0x3252924c941c89a2948),(1111,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step382070 : Forces 13 101 14 [1,4,7,0,10,0,3,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step421032 : Forces 13 101 15 [1,4,7,13,10,0,3,0,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step421033 : Forces 13 101 15 [1,4,7,13,10,14,3,0,9,0,6,2] [] Required := by
  refine collision 1 4 4 6 24 ?_
  decide +kernel

theorem step421034 : Forces 13 101 15 [1,4,7,13,10,0,3,14,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step421035 : Forces 13 101 15 [1,4,7,13,10,0,3,0,9,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step382071 : Forces 13 101 14 [1,4,7,13,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step421032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421033⟩, True.intro⟩, step421034⟩, True.intro⟩, step421035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382072 : Forces 13 101 14 [1,4,7,0,10,13,3,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step382073 : Forces 13 101 14 [1,4,7,0,10,0,3,13,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step421036 : Forces 13 101 15 [1,4,7,0,10,0,3,0,9,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step421037 : Forces 13 101 15 [1,4,7,14,10,0,3,0,9,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step439663 : Forces 13 101 16 [1,4,7,0,10,14,3,0,9,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439664 : Forces 13 101 16 [1,4,7,15,10,14,3,0,9,13,6,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step439665 : Forces 13 101 16 [1,4,7,0,10,14,3,15,9,13,6,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step421038 : Forces 13 101 15 [1,4,7,0,10,14,3,0,9,13,6,2] [] Required := by
  refine splitGap ?_ step439663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439666 : Forces 13 101 16 [1,4,7,0,10,0,3,14,9,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439667 : Forces 13 101 16 [1,4,7,15,10,0,3,14,9,13,6,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step439668 : Forces 13 101 16 [1,4,7,0,10,15,3,14,9,13,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step421039 : Forces 13 101 15 [1,4,7,0,10,0,3,14,9,13,6,2] [] Required := by
  refine splitGap ?_ step439666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439667⟩, True.intro⟩, step439668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382074 : Forces 13 101 14 [1,4,7,0,10,0,3,0,9,13,6,2] [] Required := by
  refine splitGap ?_ step421036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421037⟩, True.intro⟩, step421038⟩, True.intro⟩, step421039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310632 : Forces 13 101 13 [1,4,7,0,10,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step382070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382071⟩, True.intro⟩, step382072⟩, True.intro⟩, step382073⟩, True.intro⟩, step382074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217646 : Forces 13 101 12 [1,4,7,0,10,0,3,0,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step310632
  decide +kernel

theorem step140221 : Forces 13 101 11 [1,4,7,0,10,0,3,0,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step217646
  decide +kernel

theorem step140222 : Forces 13 101 11 [1,4,7,0,0,10,3,0,9,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x193149264a0e21061e58841842082102),(2727,p 0x14a5112107162108),(1819,p 0x294a162108),(909,p 0x162108),(909,p 0x294a)] ?_
  decide +kernel

theorem step140223 : Forces 13 101 11 [1,4,7,0,0,0,3,10,9,0,6,2] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step140224 : Forces 13 101 11 [1,4,7,0,0,0,3,0,9,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79658841842082102),(1666,p 0x44841c7962108),(3334,p 0x1a294a)] ?_
  decide +kernel

theorem step79738 : Forces 13 101 10 [1,4,7,0,0,0,3,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step140219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140220⟩, step140221⟩, step140222⟩, True.intro⟩, step140223⟩, True.intro⟩, step140224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79739 : Forces 13 101 10 [1,4,7,0,0,0,3,0,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c89e58a41842082102),(1428,p 0x1344841c7962108)] ?_
  decide +kernel

theorem step37915 : Forces 13 101 9 [1,4,7,0,0,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step79733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79734⟩, step79735⟩, step79736⟩, True.intro⟩, step79737⟩, step79738⟩, step79739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16963 : Forces 13 101 8 [1,4,7,0,0,0,3,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37915
  decide +kernel

theorem step79740 : Forces 13 101 10 [1,4,0,7,0,0,3,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79741 : Forces 13 101 10 [1,4,9,7,0,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step140225 : Forces 13 101 11 [1,4,0,7,9,0,3,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140226 : Forces 13 101 11 [1,4,10,7,9,0,3,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step217647 : Forces 13 101 12 [1,4,0,7,9,10,3,0,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step217648 : Forces 13 101 12 [1,4,11,7,9,10,3,0,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step310633 : Forces 13 101 13 [1,4,0,7,9,10,3,11,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step310634 : Forces 13 101 13 [1,4,12,7,9,10,3,11,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step310635 : Forces 13 101 13 [1,4,0,7,9,10,3,11,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step439669 : Forces 13 101 16 [1,4,0,7,9,10,3,11,0,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step439670 : Forces 13 101 16 [1,4,15,7,9,10,3,11,0,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step439671 : Forces 13 101 16 [1,4,0,7,9,10,3,11,15,12,6,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step421040 : Forces 13 101 15 [1,4,0,7,9,10,3,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step439669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382075 : Forces 13 101 14 [1,4,0,7,9,10,3,11,0,12,6,2] [] Required := by
  refine advance 6 8 ?_ step421040
  decide +kernel

theorem step310636 : Forces 13 101 13 [1,4,0,7,9,10,3,11,0,12,6,2] [] Required := by
  refine advance 5 7 ?_ step382075
  decide +kernel

theorem step217649 : Forces 13 101 12 [1,4,0,7,9,10,3,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step310633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310635⟩, step310636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310637 : Forces 13 101 13 [1,4,0,7,9,10,3,0,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310638 : Forces 13 101 13 [1,4,12,7,9,10,3,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step310639 : Forces 13 101 13 [1,4,0,7,9,10,3,12,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step310640 : Forces 13 101 13 [1,4,0,7,9,10,3,0,11,12,6,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step217650 : Forces 13 101 12 [1,4,0,7,9,10,3,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step310637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310639⟩, True.intro⟩, step310640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217651 : Forces 13 101 12 [1,4,0,7,9,10,3,0,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step140227 : Forces 13 101 11 [1,4,0,7,9,10,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step217647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217649⟩, step217650⟩, step217651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217652 : Forces 13 101 12 [1,4,0,7,9,0,3,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217653 : Forces 13 101 12 [1,4,11,7,9,0,3,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310641 : Forces 13 101 13 [1,4,0,7,9,11,3,10,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step310642 : Forces 13 101 13 [1,4,12,7,9,11,3,10,0,0,6,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step439672 : Forces 13 101 16 [1,4,0,7,9,11,3,10,12,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439673 : Forces 13 101 16 [1,4,15,7,9,11,3,10,12,0,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step439674 : Forces 13 101 16 [1,4,0,7,9,11,3,10,12,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step421041 : Forces 13 101 15 [1,4,0,7,9,11,3,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step439672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382076 : Forces 13 101 14 [1,4,0,7,9,11,3,10,12,0,6,2] [] Required := by
  refine advance 5 7 ?_ step421041
  decide +kernel

theorem step310643 : Forces 13 101 13 [1,4,0,7,9,11,3,10,12,0,6,2] [] Required := by
  refine advance 6 8 ?_ step382076
  decide +kernel

theorem step310644 : Forces 13 101 13 [1,4,0,7,9,11,3,10,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step217654 : Forces 13 101 12 [1,4,0,7,9,11,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step310641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310643⟩, step310644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310645 : Forces 13 101 13 [1,4,0,7,9,0,3,10,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310646 : Forces 13 101 13 [1,4,12,7,9,0,3,10,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step310647 : Forces 13 101 13 [1,4,0,7,9,12,3,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step421042 : Forces 13 101 15 [1,4,0,7,9,0,3,10,11,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421043 : Forces 13 101 15 [1,4,14,7,9,0,3,10,11,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step421044 : Forces 13 101 15 [1,4,0,7,9,14,3,10,11,12,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step382077 : Forces 13 101 14 [1,4,0,7,9,0,3,10,11,12,6,2] [] Required := by
  refine splitGap ?_ step421042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421043⟩, True.intro⟩, True.intro⟩, step421044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310648 : Forces 13 101 13 [1,4,0,7,9,0,3,10,11,12,6,2] [] Required := by
  refine advance 6 8 ?_ step382077
  decide +kernel

theorem step217655 : Forces 13 101 12 [1,4,0,7,9,0,3,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step310645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310646⟩, True.intro⟩, True.intro⟩, step310647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310649 : Forces 13 101 13 [1,4,0,7,9,0,3,10,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310650 : Forces 13 101 13 [1,4,12,7,9,0,3,10,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421045 : Forces 13 101 15 [1,4,0,7,9,12,3,10,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421046 : Forces 13 101 15 [1,4,14,7,9,12,3,10,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421047 : Forces 13 101 15 [1,4,0,7,9,12,3,10,14,11,6,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step382078 : Forces 13 101 14 [1,4,0,7,9,12,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step421045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310651 : Forces 13 101 13 [1,4,0,7,9,12,3,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step382078
  decide +kernel

theorem step421048 : Forces 13 101 15 [1,4,0,7,9,0,3,10,12,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step421049 : Forces 13 101 15 [1,4,14,7,9,0,3,10,12,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421050 : Forces 13 101 15 [1,4,0,7,9,14,3,10,12,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step382079 : Forces 13 101 14 [1,4,0,7,9,0,3,10,12,11,6,2] [] Required := by
  refine splitGap ?_ step421048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421049⟩, True.intro⟩, True.intro⟩, step421050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310652 : Forces 13 101 13 [1,4,0,7,9,0,3,10,12,11,6,2] [] Required := by
  refine advance 6 8 ?_ step382079
  decide +kernel

theorem step217656 : Forces 13 101 12 [1,4,0,7,9,0,3,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step310649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310650⟩, True.intro⟩, True.intro⟩, step310651⟩, True.intro⟩, True.intro⟩, step310652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140228 : Forces 13 101 11 [1,4,0,7,9,0,3,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step217652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217653⟩, True.intro⟩, True.intro⟩, step217654⟩, True.intro⟩, True.intro⟩, step217655⟩, step217656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217657 : Forces 13 101 12 [1,4,0,7,9,0,3,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217658 : Forces 13 101 12 [1,4,11,7,9,0,3,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step310653 : Forces 13 101 13 [1,4,0,7,9,11,3,0,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310654 : Forces 13 101 13 [1,4,12,7,9,11,3,0,10,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step382080 : Forces 13 101 14 [1,4,0,7,9,11,3,12,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step382081 : Forces 13 101 14 [1,4,13,7,9,11,3,12,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step382082 : Forces 13 101 14 [1,4,0,7,9,11,3,12,10,13,6,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step310655 : Forces 13 101 13 [1,4,0,7,9,11,3,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step382080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310656 : Forces 13 101 13 [1,4,0,7,9,11,3,0,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step217659 : Forces 13 101 12 [1,4,0,7,9,11,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step310653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310655⟩, True.intro⟩, step310656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310657 : Forces 13 101 13 [1,4,0,7,9,0,3,11,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step310658 : Forces 13 101 13 [1,4,12,7,9,0,3,11,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step310659 : Forces 13 101 13 [1,4,0,7,9,12,3,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step382083 : Forces 13 101 14 [1,4,0,7,9,0,3,11,10,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step382084 : Forces 13 101 14 [1,4,13,7,9,0,3,11,10,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step382085 : Forces 13 101 14 [1,4,0,7,9,13,3,11,10,12,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step310660 : Forces 13 101 13 [1,4,0,7,9,0,3,11,10,12,6,2] [] Required := by
  refine splitGap ?_ step382083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382084⟩, True.intro⟩, True.intro⟩, step382085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217660 : Forces 13 101 12 [1,4,0,7,9,0,3,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step310657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310658⟩, True.intro⟩, True.intro⟩, step310659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310661 : Forces 13 101 13 [1,4,0,7,9,0,3,0,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310662 : Forces 13 101 13 [1,4,12,7,9,0,3,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310663 : Forces 13 101 13 [1,4,0,7,9,12,3,0,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step382086 : Forces 13 101 14 [1,4,0,7,9,0,3,12,10,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step382087 : Forces 13 101 14 [1,4,13,7,9,0,3,12,10,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382088 : Forces 13 101 14 [1,4,0,7,9,13,3,12,10,11,6,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step310664 : Forces 13 101 13 [1,4,0,7,9,0,3,12,10,11,6,2] [] Required := by
  refine splitGap ?_ step382086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382087⟩, True.intro⟩, True.intro⟩, step382088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217661 : Forces 13 101 12 [1,4,0,7,9,0,3,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step310661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310662⟩, True.intro⟩, True.intro⟩, step310663⟩, True.intro⟩, step310664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140229 : Forces 13 101 11 [1,4,0,7,9,0,3,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step217657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217658⟩, True.intro⟩, True.intro⟩, step217659⟩, True.intro⟩, step217660⟩, True.intro⟩, step217661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140230 : Forces 13 101 11 [1,4,0,7,9,0,3,0,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79742 : Forces 13 101 10 [1,4,0,7,9,0,3,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step140225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140226⟩, True.intro⟩, True.intro⟩, step140227⟩, True.intro⟩, step140228⟩, step140229⟩, step140230⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
