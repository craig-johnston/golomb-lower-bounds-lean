import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24713 : Forces 13 101 9 [1,2,0,0,7,0,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24714 : Forces 13 101 9 [1,2,8,0,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step24715 : Forces 13 101 9 [1,2,0,8,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step24716 : Forces 13 101 9 [1,2,0,0,7,8,0,0,0,6,5,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step107007 : Forces 13 101 11 [1,2,0,0,7,0,8,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step107008 : Forces 13 101 11 [1,2,10,0,7,0,8,0,0,6,5,4] [] Required := by
  refine priced 2 [(2,p 0x4c84202108)] ?_
  decide +kernel

theorem step261791 : Forces 13 101 13 [1,2,0,10,7,0,8,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261792 : Forces 13 101 13 [1,2,12,10,7,0,8,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352701 : Forces 13 101 14 [1,2,0,10,7,12,8,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352702 : Forces 13 101 14 [1,2,13,10,7,12,8,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405664 : Forces 13 101 15 [1,2,0,10,7,12,8,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405665 : Forces 13 101 15 [1,2,14,10,7,12,8,13,0,6,5,4] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step405666 : Forces 13 101 15 [1,2,0,10,7,12,8,13,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352703 : Forces 13 101 14 [1,2,0,10,7,12,8,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352704 : Forces 13 101 14 [1,2,0,10,7,12,8,0,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261793 : Forces 13 101 13 [1,2,0,10,7,12,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352703⟩, step352704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352705 : Forces 13 101 14 [1,2,0,10,7,0,8,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352706 : Forces 13 101 14 [1,2,13,10,7,0,8,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352707 : Forces 13 101 14 [1,2,0,10,7,13,8,12,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step405667 : Forces 13 101 15 [1,2,0,10,7,0,8,12,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405668 : Forces 13 101 15 [1,2,14,10,7,0,8,12,13,6,5,4] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step405669 : Forces 13 101 15 [1,2,0,10,7,14,8,12,13,6,5,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step352708 : Forces 13 101 14 [1,2,0,10,7,0,8,12,13,6,5,4] [] Required := by
  refine splitGap ?_ step405667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405668⟩, True.intro⟩, True.intro⟩, step405669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261794 : Forces 13 101 13 [1,2,0,10,7,0,8,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352706⟩, True.intro⟩, True.intro⟩, step352707⟩, True.intro⟩, True.intro⟩, step352708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352709 : Forces 13 101 14 [1,2,0,10,7,0,8,0,12,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step352710 : Forces 13 101 14 [1,2,13,10,7,0,8,0,12,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405670 : Forces 13 101 15 [1,2,0,10,7,13,8,0,12,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405671 : Forces 13 101 15 [1,2,14,10,7,13,8,0,12,6,5,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step444670 : Forces 13 101 17 [1,2,0,10,7,13,8,14,12,6,5,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444671 : Forces 13 101 17 [1,2,16,10,7,13,8,14,12,6,5,4] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step432841 : Forces 13 101 16 [1,2,0,10,7,13,8,14,12,6,5,4] [] Required := by
  refine splitGap ?_ step444670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405672 : Forces 13 101 15 [1,2,0,10,7,13,8,14,12,6,5,4] [] Required := by
  refine advance 9 12 ?_ step432841
  decide +kernel

theorem step352711 : Forces 13 101 14 [1,2,0,10,7,13,8,0,12,6,5,4] [] Required := by
  refine splitGap ?_ step405670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405673 : Forces 13 101 15 [1,2,0,10,7,0,8,13,12,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405674 : Forces 13 101 15 [1,2,14,10,7,0,8,13,12,6,5,4] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step405675 : Forces 13 101 15 [1,2,0,10,7,14,8,13,12,6,5,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step352712 : Forces 13 101 14 [1,2,0,10,7,0,8,13,12,6,5,4] [] Required := by
  refine splitGap ?_ step405673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405674⟩, True.intro⟩, True.intro⟩, step405675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261795 : Forces 13 101 13 [1,2,0,10,7,0,8,0,12,6,5,4] [] Required := by
  refine splitGap ?_ step352709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352710⟩, True.intro⟩, True.intro⟩, step352711⟩, True.intro⟩, step352712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173623 : Forces 13 101 12 [1,2,0,10,7,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261792⟩, True.intro⟩, True.intro⟩, step261793⟩, True.intro⟩, step261794⟩, step261795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107009 : Forces 13 101 11 [1,2,0,10,7,0,8,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173623
  decide +kernel

theorem step107010 : Forces 13 101 11 [1,2,0,0,7,10,8,0,0,6,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x32990838b1c318818c2),(2222,p 0x2a890838b1c318818c2),(2223,p 0x84202108)] ?_
  decide +kernel

theorem step261796 : Forces 13 101 13 [1,2,0,0,7,0,8,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step261797 : Forces 13 101 13 [1,2,12,0,7,0,8,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352713 : Forces 13 101 14 [1,2,0,12,7,0,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352714 : Forces 13 101 14 [1,2,13,12,7,0,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405676 : Forces 13 101 15 [1,2,0,12,7,13,8,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405677 : Forces 13 101 15 [1,2,14,12,7,13,8,10,0,6,5,4] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step405678 : Forces 13 101 15 [1,2,0,12,7,13,8,10,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352715 : Forces 13 101 14 [1,2,0,12,7,13,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352716 : Forces 13 101 14 [1,2,0,12,7,0,8,10,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261798 : Forces 13 101 13 [1,2,0,12,7,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352714⟩, True.intro⟩, True.intro⟩, step352715⟩, True.intro⟩, True.intro⟩, step352716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352717 : Forces 13 101 14 [1,2,0,0,7,12,8,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352718 : Forces 13 101 14 [1,2,13,0,7,12,8,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352719 : Forces 13 101 14 [1,2,0,13,7,12,8,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step352720 : Forces 13 101 14 [1,2,0,0,7,12,8,10,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261799 : Forces 13 101 13 [1,2,0,0,7,12,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352718⟩, step352719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261800 : Forces 13 101 13 [1,2,0,0,7,0,8,10,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173624 : Forces 13 101 12 [1,2,0,0,7,0,8,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261797⟩, step261798⟩, True.intro⟩, step261799⟩, True.intro⟩, True.intro⟩, step261800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107011 : Forces 13 101 11 [1,2,0,0,7,0,8,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173624
  decide +kernel

theorem step107012 : Forces 13 101 11 [1,2,0,0,7,0,8,0,10,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step55085 : Forces 13 101 10 [1,2,0,0,7,0,8,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step107007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107008⟩, step107009⟩, True.intro⟩, step107010⟩, True.intro⟩, step107011⟩, step107012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24717 : Forces 13 101 9 [1,2,0,0,7,0,8,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55085
  decide +kernel

theorem step107013 : Forces 13 101 11 [1,2,0,0,7,0,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step107014 : Forces 13 101 11 [1,2,10,0,7,0,0,8,0,6,5,4] [] Required := by
  refine priced 1 [(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step261801 : Forces 13 101 13 [1,2,0,10,7,0,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step261802 : Forces 13 101 13 [1,2,12,10,7,0,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352721 : Forces 13 101 14 [1,2,0,10,7,12,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352722 : Forces 13 101 14 [1,2,13,10,7,12,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405679 : Forces 13 101 15 [1,2,0,10,7,12,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405680 : Forces 13 101 15 [1,2,14,10,7,12,13,8,0,6,5,4] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step405681 : Forces 13 101 15 [1,2,0,10,7,12,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352723 : Forces 13 101 14 [1,2,0,10,7,12,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352724 : Forces 13 101 14 [1,2,0,10,7,12,0,8,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261803 : Forces 13 101 13 [1,2,0,10,7,12,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352723⟩, True.intro⟩, step352724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352725 : Forces 13 101 14 [1,2,0,10,7,0,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352726 : Forces 13 101 14 [1,2,13,10,7,0,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352727 : Forces 13 101 14 [1,2,0,10,7,13,12,8,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352728 : Forces 13 101 14 [1,2,0,10,7,0,12,8,13,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2)] ?_
  decide +kernel

theorem step261804 : Forces 13 101 13 [1,2,0,10,7,0,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352726⟩, True.intro⟩, True.intro⟩, step352727⟩, True.intro⟩, True.intro⟩, step352728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261805 : Forces 13 101 13 [1,2,0,10,7,0,0,8,12,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step173625 : Forces 13 101 12 [1,2,0,10,7,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261802⟩, True.intro⟩, True.intro⟩, step261803⟩, step261804⟩, True.intro⟩, step261805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107015 : Forces 13 101 11 [1,2,0,10,7,0,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173625
  decide +kernel

theorem step261806 : Forces 13 101 13 [1,2,0,0,7,10,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step261807 : Forces 13 101 13 [1,2,12,0,7,10,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352729 : Forces 13 101 14 [1,2,0,12,7,10,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352730 : Forces 13 101 14 [1,2,13,12,7,10,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405682 : Forces 13 101 15 [1,2,0,12,7,10,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405683 : Forces 13 101 15 [1,2,14,12,7,10,13,8,0,6,5,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step405684 : Forces 13 101 15 [1,2,0,12,7,10,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352731 : Forces 13 101 14 [1,2,0,12,7,10,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352732 : Forces 13 101 14 [1,2,0,12,7,10,0,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261808 : Forces 13 101 13 [1,2,0,12,7,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352731⟩, True.intro⟩, step352732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352733 : Forces 13 101 14 [1,2,0,0,7,10,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352734 : Forces 13 101 14 [1,2,13,0,7,10,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352735 : Forces 13 101 14 [1,2,0,13,7,10,12,8,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step352736 : Forces 13 101 14 [1,2,0,0,7,10,12,8,13,6,5,4] [] Required := by
  refine priced 9999 [(3333,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step261809 : Forces 13 101 13 [1,2,0,0,7,10,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352734⟩, step352735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261810 : Forces 13 101 13 [1,2,0,0,7,10,0,8,12,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step173626 : Forces 13 101 12 [1,2,0,0,7,10,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261807⟩, step261808⟩, True.intro⟩, True.intro⟩, step261809⟩, True.intro⟩, step261810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107016 : Forces 13 101 11 [1,2,0,0,7,10,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173626
  decide +kernel

theorem step261811 : Forces 13 101 13 [1,2,0,0,7,0,10,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step261812 : Forces 13 101 13 [1,2,12,0,7,0,10,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352737 : Forces 13 101 14 [1,2,0,12,7,0,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352738 : Forces 13 101 14 [1,2,13,12,7,0,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405685 : Forces 13 101 15 [1,2,0,12,7,13,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405686 : Forces 13 101 15 [1,2,14,12,7,13,10,8,0,6,5,4] [] Required := by
  refine priced 4 [(1,p 0x2a4a50),(1,p 0x4a52)] ?_
  decide +kernel

theorem step405687 : Forces 13 101 15 [1,2,0,12,7,13,10,8,14,6,5,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step352739 : Forces 13 101 14 [1,2,0,12,7,13,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352740 : Forces 13 101 14 [1,2,0,12,7,0,10,8,13,6,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step261813 : Forces 13 101 13 [1,2,0,12,7,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352738⟩, True.intro⟩, True.intro⟩, step352739⟩, True.intro⟩, True.intro⟩, step352740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352741 : Forces 13 101 14 [1,2,0,0,7,12,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352742 : Forces 13 101 14 [1,2,13,0,7,12,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405688 : Forces 13 101 15 [1,2,0,13,7,12,10,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405689 : Forces 13 101 15 [1,2,14,13,7,12,10,8,0,6,5,4] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step405690 : Forces 13 101 15 [1,2,0,13,7,12,10,8,14,6,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step352743 : Forces 13 101 14 [1,2,0,13,7,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352744 : Forces 13 101 14 [1,2,0,0,7,12,10,8,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261814 : Forces 13 101 13 [1,2,0,0,7,12,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352742⟩, step352743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261815 : Forces 13 101 13 [1,2,0,0,7,0,10,8,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173627 : Forces 13 101 12 [1,2,0,0,7,0,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261812⟩, step261813⟩, True.intro⟩, step261814⟩, True.intro⟩, True.intro⟩, step261815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107017 : Forces 13 101 11 [1,2,0,0,7,0,10,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173627
  decide +kernel

theorem step107018 : Forces 13 101 11 [1,2,0,0,7,0,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step55086 : Forces 13 101 10 [1,2,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step107013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107014⟩, step107015⟩, True.intro⟩, step107016⟩, step107017⟩, True.intro⟩, step107018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24718 : Forces 13 101 9 [1,2,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55086
  decide +kernel

theorem step24719 : Forces 13 101 9 [1,2,0,0,7,0,0,0,8,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step11088 : Forces 13 101 8 [1,2,0,0,7,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step24713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24714⟩, step24715⟩, True.intro⟩, step24716⟩, step24717⟩, step24718⟩, step24719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24720 : Forces 13 101 9 [1,2,0,0,0,7,0,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24721 : Forces 13 101 9 [1,2,8,0,0,7,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 11 11 ?_
  decide +kernel

theorem step107019 : Forces 13 101 11 [1,2,0,8,0,7,0,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step107020 : Forces 13 101 11 [1,2,10,8,0,7,0,0,0,6,5,4] [] Required := by
  refine priced 5 [(1,p 0x5a924d11ce61a2948),(2,p 0x44739c294a)] ?_
  decide +kernel

theorem step261816 : Forces 13 101 13 [1,2,0,8,10,7,0,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step261817 : Forces 13 101 13 [1,2,12,8,10,7,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352745 : Forces 13 101 14 [1,2,0,8,10,7,12,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352746 : Forces 13 101 14 [1,2,13,8,10,7,12,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352747 : Forces 13 101 14 [1,2,0,8,10,7,12,13,0,6,5,4] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step352748 : Forces 13 101 14 [1,2,0,8,10,7,12,0,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261818 : Forces 13 101 13 [1,2,0,8,10,7,12,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352747⟩, step352748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352749 : Forces 13 101 14 [1,2,0,8,10,7,0,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352750 : Forces 13 101 14 [1,2,13,8,10,7,0,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352751 : Forces 13 101 14 [1,2,0,8,10,7,13,12,0,6,5,4] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step352752 : Forces 13 101 14 [1,2,0,8,10,7,0,12,13,6,5,4] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step261819 : Forces 13 101 13 [1,2,0,8,10,7,0,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352751⟩, True.intro⟩, step352752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261820 : Forces 13 101 13 [1,2,0,8,10,7,0,0,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173628 : Forces 13 101 12 [1,2,0,8,10,7,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261818⟩, step261819⟩, step261820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107021 : Forces 13 101 11 [1,2,0,8,10,7,0,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173628
  decide +kernel

theorem step261821 : Forces 13 101 13 [1,2,0,8,0,7,10,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step261822 : Forces 13 101 13 [1,2,12,8,0,7,10,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352753 : Forces 13 101 14 [1,2,0,8,12,7,10,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352754 : Forces 13 101 14 [1,2,13,8,12,7,10,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405691 : Forces 13 101 15 [1,2,0,8,12,7,10,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405692 : Forces 13 101 15 [1,2,14,8,12,7,10,13,0,6,5,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step405693 : Forces 13 101 15 [1,2,0,8,12,7,10,13,14,6,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step352755 : Forces 13 101 14 [1,2,0,8,12,7,10,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step405691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352756 : Forces 13 101 14 [1,2,0,8,12,7,10,0,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261823 : Forces 13 101 13 [1,2,0,8,12,7,10,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step352753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352755⟩, step352756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352757 : Forces 13 101 14 [1,2,0,8,0,7,10,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352758 : Forces 13 101 14 [1,2,13,8,0,7,10,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405694 : Forces 13 101 15 [1,2,0,8,13,7,10,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405695 : Forces 13 101 15 [1,2,14,8,13,7,10,12,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step405696 : Forces 13 101 15 [1,2,0,8,13,7,10,12,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352759 : Forces 13 101 14 [1,2,0,8,13,7,10,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step405694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352760 : Forces 13 101 14 [1,2,0,8,0,7,10,12,13,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261824 : Forces 13 101 13 [1,2,0,8,0,7,10,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step352757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352758⟩, True.intro⟩, step352759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261825 : Forces 13 101 13 [1,2,0,8,0,7,10,0,12,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step173629 : Forces 13 101 12 [1,2,0,8,0,7,10,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step261821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261822⟩, True.intro⟩, step261823⟩, True.intro⟩, True.intro⟩, step261824⟩, step261825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107022 : Forces 13 101 11 [1,2,0,8,0,7,10,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173629
  decide +kernel

theorem step261826 : Forces 13 101 13 [1,2,0,8,0,7,0,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261827 : Forces 13 101 13 [1,2,12,8,0,7,0,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352761 : Forces 13 101 14 [1,2,0,8,12,7,0,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352762 : Forces 13 101 14 [1,2,13,8,12,7,0,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352763 : Forces 13 101 14 [1,2,0,8,12,7,13,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step352764 : Forces 13 101 14 [1,2,0,8,12,7,0,10,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261828 : Forces 13 101 13 [1,2,0,8,12,7,0,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352763⟩, True.intro⟩, step352764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352765 : Forces 13 101 14 [1,2,0,8,0,7,12,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352766 : Forces 13 101 14 [1,2,13,8,0,7,12,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405697 : Forces 13 101 15 [1,2,0,8,13,7,12,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405698 : Forces 13 101 15 [1,2,14,8,13,7,12,10,0,6,5,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step405699 : Forces 13 101 15 [1,2,0,8,13,7,12,10,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step352767 : Forces 13 101 14 [1,2,0,8,13,7,12,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step405697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352768 : Forces 13 101 14 [1,2,0,8,0,7,12,10,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261829 : Forces 13 101 13 [1,2,0,8,0,7,12,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step352765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352766⟩, True.intro⟩, step352767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261830 : Forces 13 101 13 [1,2,0,8,0,7,0,10,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173630 : Forces 13 101 12 [1,2,0,8,0,7,0,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step261826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261827⟩, True.intro⟩, step261828⟩, True.intro⟩, step261829⟩, True.intro⟩, step261830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107023 : Forces 13 101 11 [1,2,0,8,0,7,0,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173630
  decide +kernel

theorem step107024 : Forces 13 101 11 [1,2,0,8,0,7,0,0,10,6,5,4] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step55087 : Forces 13 101 10 [1,2,0,8,0,7,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step107019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107020⟩, True.intro⟩, step107021⟩, True.intro⟩, step107022⟩, step107023⟩, step107024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24722 : Forces 13 101 9 [1,2,0,8,0,7,0,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55087
  decide +kernel

theorem step24723 : Forces 13 101 9 [1,2,0,0,8,7,0,0,0,6,5,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step24724 : Forces 13 101 9 [1,2,0,0,0,7,8,0,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step107025 : Forces 13 101 11 [1,2,0,0,0,7,0,8,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step107026 : Forces 13 101 11 [1,2,10,0,0,7,0,8,0,6,5,4] [] Required := by
  refine priced 2 [(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step261831 : Forces 13 101 13 [1,2,0,10,0,7,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step261832 : Forces 13 101 13 [1,2,12,10,0,7,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352769 : Forces 13 101 14 [1,2,0,10,12,7,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352770 : Forces 13 101 14 [1,2,13,10,12,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405700 : Forces 13 101 15 [1,2,0,10,12,7,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450513 : Forces 13 101 19 [1,2,14,10,12,7,13,8,0,6,5,4] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450514 : Forces 13 101 19 [1,2,14,10,12,7,13,8,18,6,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step449307 : Forces 13 101 18 [1,2,14,10,12,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step450513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444672 : Forces 13 101 17 [1,2,14,10,12,7,13,8,0,6,5,4] [] Required := by
  refine advance 0 3 ?_ step449307
  decide +kernel

theorem step432842 : Forces 13 101 16 [1,2,14,10,12,7,13,8,0,6,5,4] [] Required := by
  refine advance 1 3 ?_ step444672
  decide +kernel

theorem step405701 : Forces 13 101 15 [1,2,14,10,12,7,13,8,0,6,5,4] [] Required := by
  refine advance 9 12 ?_ step432842
  decide +kernel

theorem step405702 : Forces 13 101 15 [1,2,0,10,12,7,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352771 : Forces 13 101 14 [1,2,0,10,12,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352772 : Forces 13 101 14 [1,2,0,10,12,7,0,8,13,6,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step261833 : Forces 13 101 13 [1,2,0,10,12,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352771⟩, True.intro⟩, step352772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352773 : Forces 13 101 14 [1,2,0,10,0,7,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352774 : Forces 13 101 14 [1,2,13,10,0,7,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352775 : Forces 13 101 14 [1,2,0,10,13,7,12,8,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step352776 : Forces 13 101 14 [1,2,0,10,0,7,12,8,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261834 : Forces 13 101 13 [1,2,0,10,0,7,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352774⟩, True.intro⟩, step352775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261835 : Forces 13 101 13 [1,2,0,10,0,7,0,8,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step173631 : Forces 13 101 12 [1,2,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261832⟩, True.intro⟩, step261833⟩, True.intro⟩, step261834⟩, True.intro⟩, step261835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107027 : Forces 13 101 11 [1,2,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173631
  decide +kernel

theorem step261836 : Forces 13 101 13 [1,2,0,0,10,7,0,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step261837 : Forces 13 101 13 [1,2,12,0,10,7,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352777 : Forces 13 101 14 [1,2,0,12,10,7,0,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step352778 : Forces 13 101 14 [1,2,13,12,10,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405703 : Forces 13 101 15 [1,2,0,12,10,7,13,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405704 : Forces 13 101 15 [1,2,14,12,10,7,13,8,0,6,5,4] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step405705 : Forces 13 101 15 [1,2,0,12,10,7,13,8,14,6,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step352779 : Forces 13 101 14 [1,2,0,12,10,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405706 : Forces 13 101 15 [1,2,0,12,10,7,0,8,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step405707 : Forces 13 101 15 [1,2,14,12,10,7,0,8,13,6,5,4] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step405708 : Forces 13 101 15 [1,2,0,12,10,7,14,8,13,6,5,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step352780 : Forces 13 101 14 [1,2,0,12,10,7,0,8,13,6,5,4] [] Required := by
  refine splitGap ?_ step405706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261838 : Forces 13 101 13 [1,2,0,12,10,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352779⟩, True.intro⟩, step352780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352781 : Forces 13 101 14 [1,2,0,0,10,7,12,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352782 : Forces 13 101 14 [1,2,13,0,10,7,12,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405709 : Forces 13 101 15 [1,2,0,13,10,7,12,8,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405710 : Forces 13 101 15 [1,2,14,13,10,7,12,8,0,6,5,4] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step405711 : Forces 13 101 15 [1,2,0,13,10,7,12,8,14,6,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step352783 : Forces 13 101 14 [1,2,0,13,10,7,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step405709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352784 : Forces 13 101 14 [1,2,0,0,10,7,12,8,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step261839 : Forces 13 101 13 [1,2,0,0,10,7,12,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352782⟩, step352783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261840 : Forces 13 101 13 [1,2,0,0,10,7,0,8,12,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step173632 : Forces 13 101 12 [1,2,0,0,10,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261837⟩, step261838⟩, True.intro⟩, True.intro⟩, step261839⟩, True.intro⟩, step261840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107028 : Forces 13 101 11 [1,2,0,0,10,7,0,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173632
  decide +kernel

theorem step261841 : Forces 13 101 13 [1,2,0,0,0,7,10,8,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step261842 : Forces 13 101 13 [1,2,12,0,0,7,10,8,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step352785 : Forces 13 101 14 [1,2,0,12,0,7,10,8,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352786 : Forces 13 101 14 [1,2,13,12,0,7,10,8,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step352787 : Forces 13 101 14 [1,2,0,12,13,7,10,8,0,6,5,4] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step352788 : Forces 13 101 14 [1,2,0,12,0,7,10,8,13,6,5,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step261843 : Forces 13 101 13 [1,2,0,12,0,7,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step352785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352786⟩, True.intro⟩, step352787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261844 : Forces 13 101 13 [1,2,0,0,12,7,10,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa9294091c318818c2)] ?_
  decide +kernel

theorem step261845 : Forces 13 101 13 [1,2,0,0,0,7,10,8,12,6,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173633 : Forces 13 101 12 [1,2,0,0,0,7,10,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step261841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261842⟩, step261843⟩, step261844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107029 : Forces 13 101 11 [1,2,0,0,0,7,10,8,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step173633
  decide +kernel

theorem step107030 : Forces 13 101 11 [1,2,0,0,0,7,0,8,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step55088 : Forces 13 101 10 [1,2,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step107025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107026⟩, step107027⟩, step107028⟩, True.intro⟩, step107029⟩, True.intro⟩, step107030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24725 : Forces 13 101 9 [1,2,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step55088
  decide +kernel

theorem step24726 : Forces 13 101 9 [1,2,0,0,0,7,0,0,8,6,5,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11089 : Forces 13 101 8 [1,2,0,0,0,7,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step24720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24721⟩, step24722⟩, step24723⟩, True.intro⟩, step24724⟩, step24725⟩, step24726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
