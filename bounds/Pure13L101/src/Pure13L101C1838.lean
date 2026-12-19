import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45487 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45488 : Forces 13 101 9 [2,1,8,0,7,0,6,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157009 : Forces 13 101 11 [2,1,0,8,7,0,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step157010 : Forces 13 101 11 [2,1,10,8,7,0,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step239239 : Forces 13 101 12 [2,1,0,8,7,10,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239240 : Forces 13 101 12 [2,1,11,8,7,10,6,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step239241 : Forces 13 101 12 [2,1,0,8,7,10,6,11,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step334665 : Forces 13 101 13 [2,1,0,8,7,10,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334666 : Forces 13 101 13 [2,1,12,8,7,10,6,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step334667 : Forces 13 101 13 [2,1,0,8,7,10,6,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step334668 : Forces 13 101 13 [2,1,0,8,7,10,6,0,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239242 : Forces 13 101 12 [2,1,0,8,7,10,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334667⟩, True.intro⟩, step334668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239243 : Forces 13 101 12 [2,1,0,8,7,10,6,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157011 : Forces 13 101 11 [2,1,0,8,7,10,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239241⟩, step239242⟩, step239243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239244 : Forces 13 101 12 [2,1,0,8,7,0,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239245 : Forces 13 101 12 [2,1,11,8,7,0,6,10,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step334669 : Forces 13 101 13 [2,1,0,8,7,11,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334670 : Forces 13 101 13 [2,1,12,8,7,11,6,10,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step396692 : Forces 13 101 14 [2,1,0,8,7,11,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396693 : Forces 13 101 14 [2,1,13,8,7,11,6,10,12,0,5,4] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step396694 : Forces 13 101 14 [2,1,0,8,7,11,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334671 : Forces 13 101 13 [2,1,0,8,7,11,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step396692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334672 : Forces 13 101 13 [2,1,0,8,7,11,6,10,0,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239246 : Forces 13 101 12 [2,1,0,8,7,11,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334671⟩, step334672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334673 : Forces 13 101 13 [2,1,0,8,7,0,6,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334674 : Forces 13 101 13 [2,1,12,8,7,0,6,10,11,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step334675 : Forces 13 101 13 [2,1,0,8,7,12,6,10,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334676 : Forces 13 101 13 [2,1,0,8,7,0,6,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239247 : Forces 13 101 12 [2,1,0,8,7,0,6,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step334673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334674⟩, True.intro⟩, True.intro⟩, step334675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239248 : Forces 13 101 12 [2,1,0,8,7,0,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157012 : Forces 13 101 11 [2,1,0,8,7,0,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239245⟩, True.intro⟩, True.intro⟩, step239246⟩, True.intro⟩, True.intro⟩, step239247⟩, step239248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239249 : Forces 13 101 12 [2,1,0,8,7,0,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239250 : Forces 13 101 12 [2,1,11,8,7,0,6,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step334677 : Forces 13 101 13 [2,1,0,8,7,11,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334678 : Forces 13 101 13 [2,1,12,8,7,11,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step334679 : Forces 13 101 13 [2,1,0,8,7,11,6,12,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334680 : Forces 13 101 13 [2,1,0,8,7,11,6,0,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239251 : Forces 13 101 12 [2,1,0,8,7,11,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334679⟩, True.intro⟩, step334680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334681 : Forces 13 101 13 [2,1,0,8,7,0,6,11,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334682 : Forces 13 101 13 [2,1,12,8,7,0,6,11,10,0,5,4] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step334683 : Forces 13 101 13 [2,1,0,8,7,12,6,11,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step334684 : Forces 13 101 13 [2,1,0,8,7,0,6,11,10,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step239252 : Forces 13 101 12 [2,1,0,8,7,0,6,11,10,0,5,4] [] Required := by
  refine splitGap ?_ step334681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334682⟩, True.intro⟩, True.intro⟩, step334683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334685 : Forces 13 101 13 [2,1,0,8,7,0,6,0,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step334686 : Forces 13 101 13 [2,1,12,8,7,0,6,0,10,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396695 : Forces 13 101 14 [2,1,0,8,7,12,6,0,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396696 : Forces 13 101 14 [2,1,13,8,7,12,6,0,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396697 : Forces 13 101 14 [2,1,0,8,7,12,6,13,10,11,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step334687 : Forces 13 101 13 [2,1,0,8,7,12,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step396695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396698 : Forces 13 101 14 [2,1,0,8,7,0,6,12,10,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step396699 : Forces 13 101 14 [2,1,13,8,7,0,6,12,10,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396700 : Forces 13 101 14 [2,1,0,8,7,13,6,12,10,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step334688 : Forces 13 101 13 [2,1,0,8,7,0,6,12,10,11,5,4] [] Required := by
  refine splitGap ?_ step396698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396699⟩, True.intro⟩, True.intro⟩, step396700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239253 : Forces 13 101 12 [2,1,0,8,7,0,6,0,10,11,5,4] [] Required := by
  refine splitGap ?_ step334685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334686⟩, True.intro⟩, True.intro⟩, step334687⟩, True.intro⟩, step334688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157013 : Forces 13 101 11 [2,1,0,8,7,0,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239250⟩, True.intro⟩, True.intro⟩, step239251⟩, True.intro⟩, step239252⟩, True.intro⟩, step239253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157014 : Forces 13 101 11 [2,1,0,8,7,0,6,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93684 : Forces 13 101 10 [2,1,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step157009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157010⟩, True.intro⟩, True.intro⟩, step157011⟩, True.intro⟩, step157012⟩, step157013⟩, step157014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45489 : Forces 13 101 9 [2,1,0,8,7,0,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93684
  decide +kernel

theorem step157015 : Forces 13 101 11 [2,1,0,0,7,8,6,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step157016 : Forces 13 101 11 [2,1,10,0,7,8,6,0,0,0,5,4] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step239254 : Forces 13 101 12 [2,1,0,10,7,8,6,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step239255 : Forces 13 101 12 [2,1,11,10,7,8,6,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step239256 : Forces 13 101 12 [2,1,0,10,7,8,6,11,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step334689 : Forces 13 101 13 [2,1,0,10,7,8,6,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334690 : Forces 13 101 13 [2,1,12,10,7,8,6,0,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396701 : Forces 13 101 14 [2,1,0,10,7,8,6,12,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396702 : Forces 13 101 14 [2,1,13,10,7,8,6,12,11,0,5,4] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step396703 : Forces 13 101 14 [2,1,0,10,7,8,6,12,11,13,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step334691 : Forces 13 101 13 [2,1,0,10,7,8,6,12,11,0,5,4] [] Required := by
  refine splitGap ?_ step396701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334692 : Forces 13 101 13 [2,1,0,10,7,8,6,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239257 : Forces 13 101 12 [2,1,0,10,7,8,6,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334691⟩, True.intro⟩, step334692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334693 : Forces 13 101 13 [2,1,0,10,7,8,6,0,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step334694 : Forces 13 101 13 [2,1,12,10,7,8,6,0,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step396704 : Forces 13 101 14 [2,1,0,10,7,8,6,12,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396705 : Forces 13 101 14 [2,1,13,10,7,8,6,12,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396706 : Forces 13 101 14 [2,1,0,10,7,8,6,12,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step334695 : Forces 13 101 13 [2,1,0,10,7,8,6,12,0,11,5,4] [] Required := by
  refine splitGap ?_ step396704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396707 : Forces 13 101 14 [2,1,0,10,7,8,6,0,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step396708 : Forces 13 101 14 [2,1,13,10,7,8,6,0,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396709 : Forces 13 101 14 [2,1,0,10,7,8,6,13,12,11,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step334696 : Forces 13 101 13 [2,1,0,10,7,8,6,0,12,11,5,4] [] Required := by
  refine splitGap ?_ step396707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239258 : Forces 13 101 12 [2,1,0,10,7,8,6,0,0,11,5,4] [] Required := by
  refine splitGap ?_ step334693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334695⟩, step334696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157017 : Forces 13 101 11 [2,1,0,10,7,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step239254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239256⟩, step239257⟩, step239258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239259 : Forces 13 101 12 [2,1,0,0,7,8,6,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239260 : Forces 13 101 12 [2,1,11,0,7,8,6,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334697 : Forces 13 101 13 [2,1,0,11,7,8,6,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334698 : Forces 13 101 13 [2,1,12,11,7,8,6,10,0,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step396710 : Forces 13 101 14 [2,1,0,11,7,8,6,10,12,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396711 : Forces 13 101 14 [2,1,13,11,7,8,6,10,12,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396712 : Forces 13 101 14 [2,1,0,11,7,8,6,10,12,13,5,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step334699 : Forces 13 101 13 [2,1,0,11,7,8,6,10,12,0,5,4] [] Required := by
  refine splitGap ?_ step396710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334700 : Forces 13 101 13 [2,1,0,11,7,8,6,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239261 : Forces 13 101 12 [2,1,0,11,7,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step334697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334699⟩, step334700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239262 : Forces 13 101 12 [2,1,0,0,7,8,6,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step239263 : Forces 13 101 12 [2,1,0,0,7,8,6,10,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157018 : Forces 13 101 11 [2,1,0,0,7,8,6,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step239259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239260⟩, step239261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239262⟩, step239263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239264 : Forces 13 101 12 [2,1,0,0,7,8,6,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239265 : Forces 13 101 12 [2,1,11,0,7,8,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334701 : Forces 13 101 13 [2,1,0,11,7,8,6,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334702 : Forces 13 101 13 [2,1,12,11,7,8,6,0,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step334703 : Forces 13 101 13 [2,1,0,11,7,8,6,12,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334704 : Forces 13 101 13 [2,1,0,11,7,8,6,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step239266 : Forces 13 101 12 [2,1,0,11,7,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334703⟩, True.intro⟩, step334704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239267 : Forces 13 101 12 [2,1,0,0,7,8,6,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step239268 : Forces 13 101 12 [2,1,0,0,7,8,6,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step157019 : Forces 13 101 11 [2,1,0,0,7,8,6,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step239264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239265⟩, step239266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239267⟩, True.intro⟩, step239268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157020 : Forces 13 101 11 [2,1,0,0,7,8,6,0,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step93685 : Forces 13 101 10 [2,1,0,0,7,8,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step157015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157016⟩, step157017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157018⟩, step157019⟩, step157020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45490 : Forces 13 101 9 [2,1,0,0,7,8,6,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93685
  decide +kernel

theorem step157021 : Forces 13 101 11 [2,1,0,0,7,0,6,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157022 : Forces 13 101 11 [2,1,10,0,7,0,6,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step239269 : Forces 13 101 12 [2,1,0,10,7,0,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239270 : Forces 13 101 12 [2,1,11,10,7,0,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239271 : Forces 13 101 12 [2,1,0,10,7,11,6,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step334705 : Forces 13 101 13 [2,1,0,10,7,0,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334706 : Forces 13 101 13 [2,1,12,10,7,0,6,8,11,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step334707 : Forces 13 101 13 [2,1,0,10,7,12,6,8,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334708 : Forces 13 101 13 [2,1,0,10,7,0,6,8,11,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step239272 : Forces 13 101 12 [2,1,0,10,7,0,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334706⟩, True.intro⟩, True.intro⟩, step334707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334709 : Forces 13 101 13 [2,1,0,10,7,0,6,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334710 : Forces 13 101 13 [2,1,12,10,7,0,6,8,0,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step396713 : Forces 13 101 14 [2,1,0,10,7,12,6,8,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396714 : Forces 13 101 14 [2,1,13,10,7,12,6,8,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step396715 : Forces 13 101 14 [2,1,0,10,7,12,6,8,13,11,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step334711 : Forces 13 101 13 [2,1,0,10,7,12,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step396713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334712 : Forces 13 101 13 [2,1,0,10,7,0,6,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239273 : Forces 13 101 12 [2,1,0,10,7,0,6,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step334709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334710⟩, True.intro⟩, True.intro⟩, step334711⟩, True.intro⟩, True.intro⟩, step334712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157023 : Forces 13 101 11 [2,1,0,10,7,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239270⟩, True.intro⟩, True.intro⟩, step239271⟩, True.intro⟩, True.intro⟩, step239272⟩, step239273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239274 : Forces 13 101 12 [2,1,0,0,7,10,6,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step239275 : Forces 13 101 12 [2,1,11,0,7,10,6,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334713 : Forces 13 101 13 [2,1,0,11,7,10,6,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334714 : Forces 13 101 13 [2,1,12,11,7,10,6,8,0,0,5,4] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step334715 : Forces 13 101 13 [2,1,0,11,7,10,6,8,12,0,5,4] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step334716 : Forces 13 101 13 [2,1,0,11,7,10,6,8,0,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239276 : Forces 13 101 12 [2,1,0,11,7,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step334713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334715⟩, step334716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334717 : Forces 13 101 13 [2,1,0,0,7,10,6,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334718 : Forces 13 101 13 [2,1,12,0,7,10,6,8,11,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step334719 : Forces 13 101 13 [2,1,0,12,7,10,6,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334720 : Forces 13 101 13 [2,1,0,0,7,10,6,8,11,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239277 : Forces 13 101 12 [2,1,0,0,7,10,6,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334718⟩, step334719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239278 : Forces 13 101 12 [2,1,0,0,7,10,6,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157024 : Forces 13 101 11 [2,1,0,0,7,10,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step239274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239275⟩, step239276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239277⟩, step239278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239279 : Forces 13 101 12 [2,1,0,0,7,0,6,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239280 : Forces 13 101 12 [2,1,11,0,7,0,6,8,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239281 : Forces 13 101 12 [2,1,0,11,7,0,6,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239282 : Forces 13 101 12 [2,1,0,0,7,11,6,8,10,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239283 : Forces 13 101 12 [2,1,0,0,7,0,6,8,10,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157025 : Forces 13 101 11 [2,1,0,0,7,0,6,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step239279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239280⟩, step239281⟩, True.intro⟩, step239282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239284 : Forces 13 101 12 [2,1,0,0,7,0,6,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239285 : Forces 13 101 12 [2,1,11,0,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334721 : Forces 13 101 13 [2,1,0,11,7,0,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334722 : Forces 13 101 13 [2,1,12,11,7,0,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334723 : Forces 13 101 13 [2,1,0,11,7,12,6,8,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step334724 : Forces 13 101 13 [2,1,0,11,7,0,6,8,12,10,5,4] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239286 : Forces 13 101 12 [2,1,0,11,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334722⟩, True.intro⟩, True.intro⟩, step334723⟩, True.intro⟩, True.intro⟩, step334724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334725 : Forces 13 101 13 [2,1,0,0,7,11,6,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step334726 : Forces 13 101 13 [2,1,12,0,7,11,6,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334727 : Forces 13 101 13 [2,1,0,12,7,11,6,8,0,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step334728 : Forces 13 101 13 [2,1,0,0,7,11,6,8,12,10,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step239287 : Forces 13 101 12 [2,1,0,0,7,11,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334726⟩, step334727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239288 : Forces 13 101 12 [2,1,0,0,7,0,6,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step157026 : Forces 13 101 11 [2,1,0,0,7,0,6,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step239284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239285⟩, step239286⟩, True.intro⟩, step239287⟩, True.intro⟩, True.intro⟩, step239288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93686 : Forces 13 101 10 [2,1,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step157021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157022⟩, step157023⟩, True.intro⟩, step157024⟩, True.intro⟩, True.intro⟩, step157025⟩, step157026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45491 : Forces 13 101 9 [2,1,0,0,7,0,6,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93686
  decide +kernel

theorem step157027 : Forces 13 101 11 [2,1,0,0,7,0,6,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step334729 : Forces 13 101 13 [2,1,10,0,7,0,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step334730 : Forces 13 101 13 [2,1,10,12,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429334 : Forces 13 101 15 [2,1,10,0,7,12,6,0,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429335 : Forces 13 101 15 [2,1,10,14,7,12,6,0,8,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443328 : Forces 13 101 16 [2,1,10,0,7,12,6,14,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443329 : Forces 13 101 16 [2,1,10,15,7,12,6,14,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step443330 : Forces 13 101 16 [2,1,10,0,7,12,6,14,8,15,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step429336 : Forces 13 101 15 [2,1,10,0,7,12,6,14,8,0,5,4] [] Required := by
  refine splitGap ?_ step443328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429337 : Forces 13 101 15 [2,1,10,0,7,12,6,0,8,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step396716 : Forces 13 101 14 [2,1,10,0,7,12,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step429334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429336⟩, True.intro⟩, step429337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334731 : Forces 13 101 13 [2,1,10,0,7,12,6,0,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396716
  decide +kernel

theorem step429338 : Forces 13 101 15 [2,1,10,0,7,0,6,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429339 : Forces 13 101 15 [2,1,10,14,7,0,6,12,8,0,5,4] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143188)] ?_
  decide +kernel

theorem step429340 : Forces 13 101 15 [2,1,10,0,7,14,6,12,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step443331 : Forces 13 101 16 [2,1,10,0,7,0,6,12,8,14,5,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step443332 : Forces 13 101 16 [2,1,10,15,7,0,6,12,8,14,5,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step443333 : Forces 13 101 16 [2,1,10,0,7,15,6,12,8,14,5,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step429341 : Forces 13 101 15 [2,1,10,0,7,0,6,12,8,14,5,4] [] Required := by
  refine splitGap ?_ step443331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443332⟩, True.intro⟩, step443333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396717 : Forces 13 101 14 [2,1,10,0,7,0,6,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step429338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429339⟩, True.intro⟩, step429340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334732 : Forces 13 101 13 [2,1,10,0,7,0,6,12,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396717
  decide +kernel

theorem step334733 : Forces 13 101 13 [2,1,10,0,7,0,6,0,8,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step239289 : Forces 13 101 12 [2,1,10,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step334730⟩, True.intro⟩, step334731⟩, True.intro⟩, step334732⟩, True.intro⟩, step334733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157028 : Forces 13 101 11 [2,1,10,0,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step239289
  decide +kernel

theorem step239290 : Forces 13 101 12 [2,1,0,10,7,0,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239291 : Forces 13 101 12 [2,1,11,10,7,0,6,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step239292 : Forces 13 101 12 [2,1,0,10,7,11,6,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step239293 : Forces 13 101 12 [2,1,0,10,7,0,6,11,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step334734 : Forces 13 101 13 [2,1,0,10,7,0,6,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step334735 : Forces 13 101 13 [2,1,12,10,7,0,6,0,8,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x324a0e4c83143988),(1,p 0x264a0e4473143188),(1,p 0x1321071e318a)] ?_
  decide +kernel

theorem step334736 : Forces 13 101 13 [2,1,0,10,7,12,6,0,8,11,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step334737 : Forces 13 101 13 [2,1,0,10,7,0,6,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step239294 : Forces 13 101 12 [2,1,0,10,7,0,6,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334735⟩, True.intro⟩, True.intro⟩, step334736⟩, True.intro⟩, step334737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157029 : Forces 13 101 11 [2,1,0,10,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239291⟩, True.intro⟩, True.intro⟩, step239292⟩, True.intro⟩, step239293⟩, True.intro⟩, step239294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239295 : Forces 13 101 12 [2,1,0,0,7,10,6,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396718 : Forces 13 101 14 [2,1,11,0,7,10,6,0,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396719 : Forces 13 101 14 [2,1,11,13,7,10,6,0,8,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step443334 : Forces 13 101 16 [2,1,11,0,7,10,6,13,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443335 : Forces 13 101 16 [2,1,11,15,7,10,6,13,8,0,5,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step443336 : Forces 13 101 16 [2,1,11,0,7,10,6,13,8,15,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step429342 : Forces 13 101 15 [2,1,11,0,7,10,6,13,8,0,5,4] [] Required := by
  refine splitGap ?_ step443334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396720 : Forces 13 101 14 [2,1,11,0,7,10,6,13,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429342
  decide +kernel

theorem step396721 : Forces 13 101 14 [2,1,11,0,7,10,6,0,8,13,5,4] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step334738 : Forces 13 101 13 [2,1,11,0,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step396718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396720⟩, True.intro⟩, step396721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239296 : Forces 13 101 12 [2,1,11,0,7,10,6,0,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334738
  decide +kernel

theorem step334739 : Forces 13 101 13 [2,1,0,11,7,10,6,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334740 : Forces 13 101 13 [2,1,12,11,7,10,6,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step334741 : Forces 13 101 13 [2,1,0,11,7,10,6,12,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334742 : Forces 13 101 13 [2,1,0,11,7,10,6,0,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step239297 : Forces 13 101 12 [2,1,0,11,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334741⟩, True.intro⟩, step334742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239298 : Forces 13 101 12 [2,1,0,0,7,10,6,11,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step239299 : Forces 13 101 12 [2,1,0,0,7,10,6,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157030 : Forces 13 101 11 [2,1,0,0,7,10,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step239295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239296⟩, step239297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239298⟩, True.intro⟩, step239299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239300 : Forces 13 101 12 [2,1,0,0,7,0,6,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396722 : Forces 13 101 14 [2,1,11,0,7,0,6,10,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step396723 : Forces 13 101 14 [2,1,11,13,7,0,6,10,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443337 : Forces 13 101 16 [2,1,11,0,7,13,6,10,8,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443338 : Forces 13 101 16 [2,1,11,15,7,13,6,10,8,0,5,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step443339 : Forces 13 101 16 [2,1,11,0,7,13,6,10,8,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step429343 : Forces 13 101 15 [2,1,11,0,7,13,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step443337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396724 : Forces 13 101 14 [2,1,11,0,7,13,6,10,8,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429343
  decide +kernel

theorem step396725 : Forces 13 101 14 [2,1,11,0,7,0,6,10,8,13,5,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step334743 : Forces 13 101 13 [2,1,11,0,7,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step396722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396723⟩, True.intro⟩, step396724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239301 : Forces 13 101 12 [2,1,11,0,7,0,6,10,8,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334743
  decide +kernel

theorem step239302 : Forces 13 101 12 [2,1,0,11,7,0,6,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239303 : Forces 13 101 12 [2,1,0,0,7,11,6,10,8,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239304 : Forces 13 101 12 [2,1,0,0,7,0,6,10,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157031 : Forces 13 101 11 [2,1,0,0,7,0,6,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step239300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239301⟩, step239302⟩, True.intro⟩, step239303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239305 : Forces 13 101 12 [2,1,0,0,7,0,6,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step239306 : Forces 13 101 12 [2,1,11,0,7,0,6,0,8,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step239307 : Forces 13 101 12 [2,1,0,11,7,0,6,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239308 : Forces 13 101 12 [2,1,0,0,7,11,6,0,8,10,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step239309 : Forces 13 101 12 [2,1,0,0,7,0,6,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step157032 : Forces 13 101 11 [2,1,0,0,7,0,6,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step239305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239306⟩, step239307⟩, True.intro⟩, step239308⟩, True.intro⟩, step239309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93687 : Forces 13 101 10 [2,1,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step157027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157028⟩, step157029⟩, True.intro⟩, step157030⟩, True.intro⟩, step157031⟩, True.intro⟩, step157032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45492 : Forces 13 101 9 [2,1,0,0,7,0,6,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93687
  decide +kernel

theorem step157033 : Forces 13 101 11 [2,1,0,0,7,0,6,0,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157034 : Forces 13 101 11 [2,1,10,0,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step157035 : Forces 13 101 11 [2,1,0,10,7,0,6,0,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step157036 : Forces 13 101 11 [2,1,0,0,7,10,6,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step239310 : Forces 13 101 12 [2,1,0,0,7,0,6,10,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step239311 : Forces 13 101 12 [2,1,11,0,7,0,6,10,0,8,5,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step334744 : Forces 13 101 13 [2,1,0,11,7,0,6,10,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step334745 : Forces 13 101 13 [2,1,12,11,7,0,6,10,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step334746 : Forces 13 101 13 [2,1,0,11,7,12,6,10,0,8,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step334747 : Forces 13 101 13 [2,1,0,11,7,0,6,10,12,8,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step239312 : Forces 13 101 12 [2,1,0,11,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step334744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334745⟩, True.intro⟩, True.intro⟩, step334746⟩, True.intro⟩, True.intro⟩, step334747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239313 : Forces 13 101 12 [2,1,0,0,7,11,6,10,0,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239314 : Forces 13 101 12 [2,1,0,0,7,0,6,10,11,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157037 : Forces 13 101 11 [2,1,0,0,7,0,6,10,0,8,5,4] [] Required := by
  refine splitGap ?_ step239310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239311⟩, step239312⟩, True.intro⟩, step239313⟩, True.intro⟩, True.intro⟩, step239314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239315 : Forces 13 101 12 [2,1,0,0,7,0,6,0,10,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step239316 : Forces 13 101 12 [2,1,11,0,7,0,6,0,10,8,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step239317 : Forces 13 101 12 [2,1,0,11,7,0,6,0,10,8,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step239318 : Forces 13 101 12 [2,1,0,0,7,11,6,0,10,8,5,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step239319 : Forces 13 101 12 [2,1,0,0,7,0,6,11,10,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step157038 : Forces 13 101 11 [2,1,0,0,7,0,6,0,10,8,5,4] [] Required := by
  refine splitGap ?_ step239315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239316⟩, step239317⟩, True.intro⟩, step239318⟩, True.intro⟩, step239319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93688 : Forces 13 101 10 [2,1,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine splitGap ?_ step157033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157034⟩, step157035⟩, True.intro⟩, step157036⟩, True.intro⟩, step157037⟩, step157038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45493 : Forces 13 101 9 [2,1,0,0,7,0,6,0,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93688
  decide +kernel

theorem step20059 : Forces 13 101 8 [2,1,0,0,7,0,6,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45488⟩, step45489⟩, True.intro⟩, step45490⟩, True.intro⟩, step45491⟩, step45492⟩, step45493⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
