import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45522 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45523 : Forces 13 101 9 [2,1,8,7,0,0,0,6,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157135 : Forces 13 101 11 [2,1,0,7,8,0,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step157136 : Forces 13 101 11 [2,1,10,7,8,0,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step239561 : Forces 13 101 12 [2,1,0,7,8,10,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239562 : Forces 13 101 12 [2,1,11,7,8,10,0,6,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step334988 : Forces 13 101 13 [2,1,0,7,8,10,11,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334989 : Forces 13 101 13 [2,1,12,7,8,10,11,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step334990 : Forces 13 101 13 [2,1,0,7,8,10,11,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step334991 : Forces 13 101 13 [2,1,0,7,8,10,11,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239563 : Forces 13 101 12 [2,1,0,7,8,10,11,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step334988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334990⟩, step334991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239564 : Forces 13 101 12 [2,1,0,7,8,10,0,6,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step334992 : Forces 13 101 13 [2,1,0,7,8,10,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334993 : Forces 13 101 13 [2,1,12,7,8,10,0,6,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step334994 : Forces 13 101 13 [2,1,0,7,8,10,12,6,0,11,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334995 : Forces 13 101 13 [2,1,0,7,8,10,0,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239565 : Forces 13 101 12 [2,1,0,7,8,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step334992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334994⟩, True.intro⟩, step334995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157137 : Forces 13 101 11 [2,1,0,7,8,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239563⟩, True.intro⟩, step239564⟩, step239565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239566 : Forces 13 101 12 [2,1,0,7,8,0,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239567 : Forces 13 101 12 [2,1,11,7,8,0,10,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step334996 : Forces 13 101 13 [2,1,0,7,8,11,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334997 : Forces 13 101 13 [2,1,12,7,8,11,10,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step334998 : Forces 13 101 13 [2,1,0,7,8,11,10,6,12,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step334999 : Forces 13 101 13 [2,1,0,7,8,11,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239568 : Forces 13 101 12 [2,1,0,7,8,11,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step334996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334998⟩, step334999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239569 : Forces 13 101 12 [2,1,0,7,8,0,10,6,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step239570 : Forces 13 101 12 [2,1,0,7,8,0,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157138 : Forces 13 101 11 [2,1,0,7,8,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239567⟩, True.intro⟩, True.intro⟩, step239568⟩, True.intro⟩, True.intro⟩, step239569⟩, step239570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157139 : Forces 13 101 11 [2,1,0,7,8,0,0,6,10,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step157140 : Forces 13 101 11 [2,1,0,7,8,0,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93705 : Forces 13 101 10 [2,1,0,7,8,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157136⟩, True.intro⟩, True.intro⟩, step157137⟩, step157138⟩, True.intro⟩, step157139⟩, step157140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45524 : Forces 13 101 9 [2,1,0,7,8,0,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93705
  decide +kernel

theorem step157141 : Forces 13 101 11 [2,1,0,7,0,8,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157142 : Forces 13 101 11 [2,1,10,7,0,8,0,6,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step239571 : Forces 13 101 12 [2,1,0,7,10,8,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step239572 : Forces 13 101 12 [2,1,11,7,10,8,0,6,0,0,5,4] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step239573 : Forces 13 101 12 [2,1,0,7,10,8,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step239574 : Forces 13 101 12 [2,1,0,7,10,8,0,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335000 : Forces 13 101 13 [2,1,0,7,10,8,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335001 : Forces 13 101 13 [2,1,12,7,10,8,0,6,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step335002 : Forces 13 101 13 [2,1,0,7,10,8,12,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step335003 : Forces 13 101 13 [2,1,0,7,10,8,0,6,12,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239575 : Forces 13 101 12 [2,1,0,7,10,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335002⟩, True.intro⟩, step335003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157143 : Forces 13 101 11 [2,1,0,7,10,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239573⟩, True.intro⟩, step239574⟩, step239575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239576 : Forces 13 101 12 [2,1,0,7,0,8,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239577 : Forces 13 101 12 [2,1,11,7,0,8,10,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step239578 : Forces 13 101 12 [2,1,0,7,11,8,10,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335004 : Forces 13 101 13 [2,1,0,7,0,8,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335005 : Forces 13 101 13 [2,1,12,7,0,8,10,6,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step335006 : Forces 13 101 13 [2,1,0,7,12,8,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335007 : Forces 13 101 13 [2,1,0,7,0,8,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239579 : Forces 13 101 12 [2,1,0,7,0,8,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335005⟩, True.intro⟩, step335006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239580 : Forces 13 101 12 [2,1,0,7,0,8,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157144 : Forces 13 101 11 [2,1,0,7,0,8,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239577⟩, True.intro⟩, step239578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239579⟩, step239580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239581 : Forces 13 101 12 [2,1,0,7,0,8,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239582 : Forces 13 101 12 [2,1,11,7,0,8,0,6,10,0,5,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step335008 : Forces 13 101 13 [2,1,0,7,11,8,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335009 : Forces 13 101 13 [2,1,12,7,11,8,0,6,10,0,5,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step335010 : Forces 13 101 13 [2,1,0,7,11,8,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step396806 : Forces 13 101 14 [2,1,0,7,11,8,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step396807 : Forces 13 101 14 [2,1,13,7,11,8,0,6,10,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step396808 : Forces 13 101 14 [2,1,0,7,11,8,13,6,10,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step335011 : Forces 13 101 13 [2,1,0,7,11,8,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step396806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239583 : Forces 13 101 12 [2,1,0,7,11,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335010⟩, True.intro⟩, True.intro⟩, step335011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335012 : Forces 13 101 13 [2,1,0,7,0,8,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335013 : Forces 13 101 13 [2,1,12,7,0,8,11,6,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335014 : Forces 13 101 13 [2,1,0,7,12,8,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step335015 : Forces 13 101 13 [2,1,0,7,0,8,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239584 : Forces 13 101 12 [2,1,0,7,0,8,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335013⟩, True.intro⟩, step335014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239585 : Forces 13 101 12 [2,1,0,7,0,8,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157145 : Forces 13 101 11 [2,1,0,7,0,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239582⟩, True.intro⟩, step239583⟩, True.intro⟩, step239584⟩, True.intro⟩, True.intro⟩, step239585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239586 : Forces 13 101 12 [2,1,0,7,0,8,0,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239587 : Forces 13 101 12 [2,1,11,7,0,8,0,6,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step239588 : Forces 13 101 12 [2,1,0,7,11,8,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step239589 : Forces 13 101 12 [2,1,0,7,0,8,11,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step239590 : Forces 13 101 12 [2,1,0,7,0,8,0,6,11,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157146 : Forces 13 101 11 [2,1,0,7,0,8,0,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239587⟩, True.intro⟩, step239588⟩, True.intro⟩, step239589⟩, True.intro⟩, step239590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93706 : Forces 13 101 10 [2,1,0,7,0,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157142⟩, True.intro⟩, step157143⟩, True.intro⟩, step157144⟩, True.intro⟩, step157145⟩, step157146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45525 : Forces 13 101 9 [2,1,0,7,0,8,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93706
  decide +kernel

theorem step157147 : Forces 13 101 11 [2,1,0,7,0,0,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157148 : Forces 13 101 11 [2,1,10,7,0,0,8,6,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step239591 : Forces 13 101 12 [2,1,0,7,10,0,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step239592 : Forces 13 101 12 [2,1,11,7,10,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335016 : Forces 13 101 13 [2,1,0,7,10,11,8,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335017 : Forces 13 101 13 [2,1,12,7,10,11,8,6,0,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335018 : Forces 13 101 13 [2,1,0,7,10,11,8,6,12,0,5,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step335019 : Forces 13 101 13 [2,1,0,7,10,11,8,6,0,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239593 : Forces 13 101 12 [2,1,0,7,10,11,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step335016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335018⟩, step335019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239594 : Forces 13 101 12 [2,1,0,7,10,0,8,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335020 : Forces 13 101 13 [2,1,0,7,10,0,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335021 : Forces 13 101 13 [2,1,12,7,10,0,8,6,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step335022 : Forces 13 101 13 [2,1,0,7,10,12,8,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step335023 : Forces 13 101 13 [2,1,0,7,10,0,8,6,12,11,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239595 : Forces 13 101 12 [2,1,0,7,10,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335021⟩, True.intro⟩, True.intro⟩, step335022⟩, True.intro⟩, True.intro⟩, step335023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157149 : Forces 13 101 11 [2,1,0,7,10,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239592⟩, True.intro⟩, True.intro⟩, step239593⟩, True.intro⟩, True.intro⟩, step239594⟩, step239595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239596 : Forces 13 101 12 [2,1,0,7,0,10,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step239597 : Forces 13 101 12 [2,1,11,7,0,10,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239598 : Forces 13 101 12 [2,1,0,7,11,10,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step335024 : Forces 13 101 13 [2,1,0,7,0,10,8,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335025 : Forces 13 101 13 [2,1,12,7,0,10,8,6,11,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step396809 : Forces 13 101 14 [2,1,0,7,12,10,8,6,11,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396810 : Forces 13 101 14 [2,1,13,7,12,10,8,6,11,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396811 : Forces 13 101 14 [2,1,0,7,12,10,8,6,11,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step335026 : Forces 13 101 13 [2,1,0,7,12,10,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step396809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335027 : Forces 13 101 13 [2,1,0,7,0,10,8,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239599 : Forces 13 101 12 [2,1,0,7,0,10,8,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step335024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335025⟩, True.intro⟩, step335026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335028 : Forces 13 101 13 [2,1,0,7,0,10,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335029 : Forces 13 101 13 [2,1,12,7,0,10,8,6,0,11,5,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step396812 : Forces 13 101 14 [2,1,0,7,12,10,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396813 : Forces 13 101 14 [2,1,13,7,12,10,8,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step396814 : Forces 13 101 14 [2,1,0,7,12,10,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step335030 : Forces 13 101 13 [2,1,0,7,12,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step396812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335031 : Forces 13 101 13 [2,1,0,7,0,10,8,6,12,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step239600 : Forces 13 101 12 [2,1,0,7,0,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step335028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335029⟩, True.intro⟩, step335030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157150 : Forces 13 101 11 [2,1,0,7,0,10,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step239596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239597⟩, True.intro⟩, step239598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239599⟩, step239600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239601 : Forces 13 101 12 [2,1,0,7,0,0,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239602 : Forces 13 101 12 [2,1,11,7,0,0,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335032 : Forces 13 101 13 [2,1,0,7,11,0,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step335033 : Forces 13 101 13 [2,1,12,7,11,0,8,6,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step396815 : Forces 13 101 14 [2,1,0,7,11,12,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396816 : Forces 13 101 14 [2,1,13,7,11,12,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step396817 : Forces 13 101 14 [2,1,0,7,11,12,8,6,10,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step335034 : Forces 13 101 13 [2,1,0,7,11,12,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step396815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335035 : Forces 13 101 13 [2,1,0,7,11,0,8,6,10,12,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step239603 : Forces 13 101 12 [2,1,0,7,11,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335033⟩, True.intro⟩, True.intro⟩, step335034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335036 : Forces 13 101 13 [2,1,0,7,0,11,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335037 : Forces 13 101 13 [2,1,12,7,0,11,8,6,10,0,5,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step335038 : Forces 13 101 13 [2,1,0,7,12,11,8,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step335039 : Forces 13 101 13 [2,1,0,7,0,11,8,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239604 : Forces 13 101 12 [2,1,0,7,0,11,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step335036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335037⟩, True.intro⟩, step335038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239605 : Forces 13 101 12 [2,1,0,7,0,0,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step157151 : Forces 13 101 11 [2,1,0,7,0,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step239601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239602⟩, True.intro⟩, step239603⟩, step239604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239606 : Forces 13 101 12 [2,1,0,7,0,0,8,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239607 : Forces 13 101 12 [2,1,11,7,0,0,8,6,0,10,5,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step335040 : Forces 13 101 13 [2,1,0,7,11,0,8,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335041 : Forces 13 101 13 [2,1,12,7,11,0,8,6,0,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step396818 : Forces 13 101 14 [2,1,0,7,11,12,8,6,0,10,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step396819 : Forces 13 101 14 [2,1,13,7,11,12,8,6,0,10,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396820 : Forces 13 101 14 [2,1,0,7,11,12,8,6,13,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step335042 : Forces 13 101 13 [2,1,0,7,11,12,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step396818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335043 : Forces 13 101 13 [2,1,0,7,11,0,8,6,12,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239608 : Forces 13 101 12 [2,1,0,7,11,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step335040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335041⟩, True.intro⟩, True.intro⟩, step335042⟩, True.intro⟩, True.intro⟩, step335043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239609 : Forces 13 101 12 [2,1,0,7,0,11,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step239610 : Forces 13 101 12 [2,1,0,7,0,0,8,6,11,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157152 : Forces 13 101 11 [2,1,0,7,0,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step239606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239607⟩, True.intro⟩, step239608⟩, step239609⟩, True.intro⟩, True.intro⟩, step239610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93707 : Forces 13 101 10 [2,1,0,7,0,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step157147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157148⟩, True.intro⟩, step157149⟩, step157150⟩, True.intro⟩, True.intro⟩, step157151⟩, step157152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45526 : Forces 13 101 9 [2,1,0,7,0,0,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93707
  decide +kernel

theorem step157153 : Forces 13 101 11 [2,1,0,7,0,0,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step157154 : Forces 13 101 11 [2,1,10,7,0,0,0,6,8,0,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step157155 : Forces 13 101 11 [2,1,0,7,10,0,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step239611 : Forces 13 101 12 [2,1,0,7,0,10,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239612 : Forces 13 101 12 [2,1,11,7,0,10,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239613 : Forces 13 101 12 [2,1,0,7,11,10,0,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335044 : Forces 13 101 13 [2,1,0,7,0,10,11,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335045 : Forces 13 101 13 [2,1,12,7,0,10,11,6,8,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step396821 : Forces 13 101 14 [2,1,0,7,12,10,11,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396822 : Forces 13 101 14 [2,1,13,7,12,10,11,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step396823 : Forces 13 101 14 [2,1,0,7,12,10,11,6,8,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step335046 : Forces 13 101 13 [2,1,0,7,12,10,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step396821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335047 : Forces 13 101 13 [2,1,0,7,0,10,11,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239614 : Forces 13 101 12 [2,1,0,7,0,10,11,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335045⟩, True.intro⟩, step335046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239615 : Forces 13 101 12 [2,1,0,7,0,10,0,6,8,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step157156 : Forces 13 101 11 [2,1,0,7,0,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239612⟩, True.intro⟩, step239613⟩, True.intro⟩, step239614⟩, True.intro⟩, True.intro⟩, step239615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239616 : Forces 13 101 12 [2,1,0,7,0,0,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239617 : Forces 13 101 12 [2,1,11,7,0,0,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step239618 : Forces 13 101 12 [2,1,0,7,11,0,10,6,8,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step335048 : Forces 13 101 13 [2,1,0,7,0,11,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335049 : Forces 13 101 13 [2,1,12,7,0,11,10,6,8,0,5,4] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481a2948),(5714,p 0x294a)] ?_
  decide +kernel

theorem step396824 : Forces 13 101 14 [2,1,0,7,12,11,10,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396825 : Forces 13 101 14 [2,1,13,7,12,11,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step396826 : Forces 13 101 14 [2,1,0,7,12,11,10,6,8,13,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step335050 : Forces 13 101 13 [2,1,0,7,12,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step396824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335051 : Forces 13 101 13 [2,1,0,7,0,11,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239619 : Forces 13 101 12 [2,1,0,7,0,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step335048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335049⟩, True.intro⟩, step335050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239620 : Forces 13 101 12 [2,1,0,7,0,0,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157157 : Forces 13 101 11 [2,1,0,7,0,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step239616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239617⟩, True.intro⟩, step239618⟩, step239619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157158 : Forces 13 101 11 [2,1,0,7,0,0,0,6,8,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93708 : Forces 13 101 10 [2,1,0,7,0,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step157153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157154⟩, True.intro⟩, step157155⟩, step157156⟩, step157157⟩, True.intro⟩, True.intro⟩, step157158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45527 : Forces 13 101 9 [2,1,0,7,0,0,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93708
  decide +kernel

theorem step157159 : Forces 13 101 11 [2,1,0,7,0,0,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step157160 : Forces 13 101 11 [2,1,10,7,0,0,0,6,0,8,5,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step157161 : Forces 13 101 11 [2,1,0,7,10,0,0,6,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step239621 : Forces 13 101 12 [2,1,0,7,0,10,0,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239622 : Forces 13 101 12 [2,1,11,7,0,10,0,6,0,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step335052 : Forces 13 101 13 [2,1,0,7,11,10,0,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step335053 : Forces 13 101 13 [2,1,12,7,11,10,0,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335054 : Forces 13 101 13 [2,1,0,7,11,10,12,6,0,8,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step335055 : Forces 13 101 13 [2,1,0,7,11,10,0,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239623 : Forces 13 101 12 [2,1,0,7,11,10,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335054⟩, True.intro⟩, step335055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239624 : Forces 13 101 12 [2,1,0,7,0,10,11,6,0,8,5,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step239625 : Forces 13 101 12 [2,1,0,7,0,10,0,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157162 : Forces 13 101 11 [2,1,0,7,0,10,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step239621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239622⟩, True.intro⟩, step239623⟩, True.intro⟩, step239624⟩, True.intro⟩, step239625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239626 : Forces 13 101 12 [2,1,0,7,0,0,10,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step239627 : Forces 13 101 12 [2,1,11,7,0,0,10,6,0,8,5,4] [] Required := by
  refine priced 9 [(1,p 0xc94940949c89e3148),(1,p 0xa4a47962948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step335056 : Forces 13 101 13 [2,1,0,7,11,0,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step335057 : Forces 13 101 13 [2,1,12,7,11,0,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429422 : Forces 13 101 15 [2,1,0,7,11,12,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429423 : Forces 13 101 15 [2,1,14,7,11,12,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429424 : Forces 13 101 15 [2,1,0,7,11,12,10,6,14,8,5,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step396827 : Forces 13 101 14 [2,1,0,7,11,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step429422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335058 : Forces 13 101 13 [2,1,0,7,11,12,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396827
  decide +kernel

theorem step335059 : Forces 13 101 13 [2,1,0,7,11,0,10,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239628 : Forces 13 101 12 [2,1,0,7,11,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335057⟩, True.intro⟩, True.intro⟩, step335058⟩, True.intro⟩, True.intro⟩, step335059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335060 : Forces 13 101 13 [2,1,0,7,0,11,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step335061 : Forces 13 101 13 [2,1,12,7,0,11,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step429425 : Forces 13 101 15 [2,1,0,7,12,11,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429426 : Forces 13 101 15 [2,1,14,7,12,11,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429427 : Forces 13 101 15 [2,1,0,7,12,11,10,6,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step396828 : Forces 13 101 14 [2,1,0,7,12,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step429425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335062 : Forces 13 101 13 [2,1,0,7,12,11,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step396828
  decide +kernel

theorem step335063 : Forces 13 101 13 [2,1,0,7,0,11,10,6,12,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step239629 : Forces 13 101 12 [2,1,0,7,0,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step335060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335061⟩, True.intro⟩, step335062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239630 : Forces 13 101 12 [2,1,0,7,0,0,10,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step157163 : Forces 13 101 11 [2,1,0,7,0,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step239626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239627⟩, True.intro⟩, step239628⟩, step239629⟩, True.intro⟩, True.intro⟩, step239630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157164 : Forces 13 101 11 [2,1,0,7,0,0,0,6,10,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93709 : Forces 13 101 10 [2,1,0,7,0,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step157159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157160⟩, True.intro⟩, step157161⟩, step157162⟩, step157163⟩, True.intro⟩, step157164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45528 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step93709
  decide +kernel

theorem step20066 : Forces 13 101 8 [2,1,0,7,0,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step45522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45523⟩, True.intro⟩, step45524⟩, step45525⟩, step45526⟩, True.intro⟩, step45527⟩, step45528⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
